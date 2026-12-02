"""Collect the files recorded on each PR for the site submission shadow replay."""
import datetime as dt
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time


FILE_PAGE = """nodes { path changeType } pageInfo { hasNextPage endCursor }"""
SEARCH = """
query($query: String!, $after: String) {
  search(query: $query, type: ISSUE, first: 100, after: $after) {
    issueCount pageInfo { hasNextPage endCursor }
    nodes { ... on PullRequest {
      number createdAt author { login } headRefOid changedFiles
      files(first: 25) { %s }
    } }
  }
}""" % FILE_PAGE
MORE_FILES = """
query($owner: String!, $name: String!, $number: Int!, $after: String!) {
  repository(owner: $owner, name: $name) { pullRequest(number: $number) {
    headRefOid files(first: 100, after: $after) { %s }
  } }
}""" % FILE_PAGE


def graphql(document, **variables):
    body = json.dumps({"query": document, "variables": variables})
    for attempt in range(4):
        result = subprocess.run(["gh", "api", "graphql", "--input", "-"], input=body,
                                capture_output=True, text=True)
        if result.returncode == 0:
            return json.loads(result.stdout)["data"]
        if attempt < 3:
            time.sleep(5 * (attempt + 1))
    raise RuntimeError(result.stderr.strip() or "GitHub query failed")


def parse_time(value):
    value = dt.datetime.fromisoformat(value.replace("Z", "+00:00"))
    if value.tzinfo is None:  # The original CLI accepts dates and interprets naive times as UTC.
        value = value.replace(tzinfo=dt.timezone.utc)
    return value.astimezone(dt.timezone.utc).replace(microsecond=0)


def timestamp(value):
    return value.strftime("%Y-%m-%dT%H:%M:%SZ")


def pull_requests(repo, start, end):
    query = f"repo:{repo} is:pr created:{timestamp(start)}..{timestamp(end)} sort:created-asc"
    page = graphql(SEARCH, query=query, after=None)["search"]
    expected = page["issueCount"]
    if expected > 1000:  # GitHub search exposes at most 1,000 results per query.
        seconds = int((end - start).total_seconds())
        if not seconds:
            raise ValueError(f"over 1,000 PRs opened at {timestamp(start)}")
        mid = start + dt.timedelta(seconds=seconds // 2)
        yield from pull_requests(repo, start, mid)
        yield from pull_requests(repo, mid + dt.timedelta(seconds=1), end)
        return
    seen = set()
    while True:
        for pr in page["nodes"]:
            if pr["number"] in seen:
                raise ValueError(f"duplicate PR #{pr['number']} in GitHub search")
            seen.add(pr["number"])
            yield pr
        if not page["pageInfo"]["hasNextPage"]:
            break
        page = graphql(SEARCH, query=query, after=page["pageInfo"]["endCursor"])["search"]
    if len(seen) != expected:
        raise ValueError(f"GitHub listed {len(seen)} of {expected} PRs for {query}")


def submitted_paths(repo, pr):
    number = pr["number"]
    page = pr["files"]
    if page is None:
        raise ValueError(f"missing file list for PR #{number}")
    files = []
    while True:
        files.extend(page["nodes"])
        if not page["pageInfo"]["hasNextPage"]:
            break
        owner, name = repo.split("/")
        current = graphql(MORE_FILES, owner=owner, name=name, number=number,
                          after=page["pageInfo"]["endCursor"])["repository"]["pullRequest"]
        if current["headRefOid"] != pr["headRefOid"]:
            raise ValueError(f"PR #{number} changed head while listing its files")
        page = current["files"]
    if len(files) != pr["changedFiles"] or len({f["path"] for f in files}) != len(files):
        raise ValueError(f"incomplete file list for PR #{number}")
    # A rename or copy contributes its destination, as in git diff --no-renames --diff-filter=AM.
    return [f["path"] for f in files
            if f["changeType"] in {"ADDED", "MODIFIED", "RENAMED", "COPIED"}
            and f["path"].startswith(("proofs/", "statements/", "reductions/"))]


def fetch_heads(repo, heads):
    if not heads:
        return
    # Reuse the clone (landed heads are usually local). Fetch missing immutable revisions in batches.
    status = subprocess.check_output(["git", "cat-file", "--batch-check=%(objecttype)"],
                                     input="\n".join(heads) + "\n", text=True,
                                     env={**os.environ, "GIT_NO_LAZY_FETCH": "1"}).splitlines()
    if len(status) != len(heads):
        raise ValueError("incomplete local Git object check")
    missing = [head for head, kind in zip(heads, status) if kind != "commit"]
    for i in range(0, len(missing), 200):
        subprocess.run(["git", "fetch", "-q", "--no-tags", "--no-write-fetch-head",
                        f"https://github.com/{repo}.git", *missing[i:i + 200]], check=True)


def collect(repo, start, end, output):
    entries = []
    for pr in pull_requests(repo, start, end):
        paths = submitted_paths(repo, pr)
        if paths:
            if not pr["author"]:
                raise ValueError(f"missing author for PR #{pr['number']}")
            entries.append((pr["number"], pr["createdAt"], pr["author"]["login"], pr["headRefOid"], paths))

    fetch_heads(repo, list(dict.fromkeys(head for _, _, _, head, _ in entries)))
    # A missing object must not leave behind an apparently successful, partial replay.
    with tempfile.TemporaryFile(mode="w+", encoding="utf-8") as staged:
        for number, at, handle, head, paths in sorted(entries):
            files = []
            for path in paths:
                content = subprocess.check_output(["git", "cat-file", "blob", f"{head}:{path}"])
                files.append({"path": path, "content": content.decode("utf-8", "replace")})
            print(json.dumps({"handle": handle, "at": at, "pr": number, "files": files}), file=staged)
        staged.seek(0)
        shutil.copyfileobj(staged, output)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: tools/shadow_replay_input.sh <from> <to> (ISO timestamps)")
    start, end = map(parse_time, sys.argv[1:])
    if start > end:
        sys.exit("the start of the time range must precede its end")
    collect(os.environ.get("REPO", "lefttosolve2/open-math-agents"), start, end, sys.stdout)
