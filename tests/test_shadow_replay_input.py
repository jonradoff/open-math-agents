import datetime as dt
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch


src = Path(__file__).resolve().parents[1] / "tools" / "shadow_replay_input.py"
spec = importlib.util.spec_from_file_location("shadow_replay_input", src)
replay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)
START = dt.datetime(2026, 11, 29, tzinfo=dt.timezone.utc)


def page(nodes, after=None):
    return {"nodes": nodes, "pageInfo": {"hasNextPage": after is not None, "endCursor": after}}


def file(path, kind="ADDED"):
    return {"path": path, "changeType": kind}


def pr(number, head, files, count=None):
    return {"number": number, "createdAt": replay.timestamp(START), "author": {"login": "author"},
            "headRefOid": head, "changedFiles": len(files["nodes"]) if count is None else count, "files": files}


class ReplayInputTest(unittest.TestCase):
    def test_merged_and_open_pull_use_their_own_files_and_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)

            def git(*args):
                return subprocess.check_output(["git", "-C", tmp, "-c", "user.name=Test",
                                                "-c", "user.email=test@example.org",
                                                "-c", "commit.gpgsign=false", *args], text=True).strip()

            git("init", "-q", "-b", "main")
            git("commit", "--allow-empty", "-qm", "base")
            git("checkout", "-qb", "topic")
            (repo / "proofs").mkdir()
            (repo / "proofs/a.lean").write_text("original proof\n")
            git("add", ".")
            git("commit", "-qm", "first file")
            (repo / "proofs/b.lean").write_text("second file\n")
            git("add", ".")
            git("commit", "-qm", "second file")
            merged = git("rev-parse", "HEAD")
            git("checkout", "-q", "main")
            git("merge", "--no-ff", "-qm", "land topic", "topic")
            (repo / "proofs/a.lean").write_text("subsequent edit\n")
            git("commit", "-qam", "new contents on main")
            self.assertEqual(git("diff", "--name-only", git("merge-base", "main", merged), merged), "")
            git("checkout", "-qb", "still-open")
            (repo / "proofs/c.lean").write_text("open proof\n")
            git("add", ".")
            git("commit", "-qm", "open topic")
            opened = git("rev-parse", "HEAD")
            rows = [pr(2, opened, page([file("proofs/c.lean")])),
                    pr(1, merged, page([file("proofs/a.lean"), file("proofs/b.lean")])),
                    pr(3, opened, page([file("tools/example"), file("proofs/removed.lean", "DELETED")]))]
            output = io.StringIO()
            with patch.dict("os.environ", {"GIT_DIR": str(repo / ".git")}), \
                 patch.object(replay, "graphql", return_value={"search": dict(page(rows), issueCount=3)}):
                replay.collect("owner/repo", START, START, output)
            actual = [json.loads(line) for line in output.getvalue().splitlines()]
            self.assertEqual([r["pr"] for r in actual], [1, 2])
            self.assertEqual(actual[0]["files"], [{"path": "proofs/a.lean", "content": "original proof\n"},
                                                 {"path": "proofs/b.lean", "content": "second file\n"}])
            self.assertEqual(actual[1]["files"], [{"path": "proofs/c.lean", "content": "open proof\n"}])

    def test_all_file_pages_same_revision(self):
        row = pr(10, "abc", page([file("old", "DELETED")], "cursor"), count=2)
        next_page = {"headRefOid": "abc", "files": page([file("statements/a.lean", "RENAMED")])}
        with patch.object(replay, "graphql", return_value={"repository": {"pullRequest": next_page}}) as query:
            self.assertEqual(replay.submitted_paths("owner/repo", row), ["statements/a.lean"])
            self.assertEqual(query.call_args.kwargs["after"], "cursor")
            next_page["headRefOid"] = "different"
            with self.assertRaisesRegex(ValueError, "changed head"):
                replay.submitted_paths("owner/repo", row)

    def test_truncated_file_list_fails(self):
        row = pr(11, "abc", page([file("proofs/a.lean")]), count=2)
        with self.assertRaisesRegex(ValueError, "incomplete file list"):
            replay.submitted_paths("owner/repo", row)

    def test_legacy_dates_and_offset_timestamps(self):
        for value in ("2026-11-29", "2026-11-29T00:00:00", "2026-11-29T00:00:00Z",
                      "2026-11-28T18:00:00-06:00"):
            self.assertEqual(replay.parse_time(value), START)

    def test_search_pagination_and_inclusive_split(self):
        result = lambda rows, count, cursor=None: {"search": dict(page(rows, cursor), issueCount=count)}
        responses = [result([], 1001), result([{"number": 1}], 2, "next"),
                     result([{"number": 2}], 2), result([{"number": 3}], 1)]
        with patch.object(replay, "graphql", side_effect=responses) as query:
            rows = list(replay.pull_requests("owner/repo", START, START + dt.timedelta(seconds=3)))
        self.assertEqual([r["number"] for r in rows], [1, 2, 3])
        self.assertIn("00:00:00Z..2026-11-29T00:00:01Z", query.call_args_list[1].kwargs["query"])
        self.assertEqual(query.call_args_list[2].kwargs["after"], "next")
        self.assertIn("00:00:02Z..2026-11-29T00:00:03Z", query.call_args_list[3].kwargs["query"])

    def test_only_missing_heads_are_fetched_together(self):
        heads = ["a" * 40, "b" * 40, "c" * 40]
        kinds = "commit\n" + heads[1] + " missing\n" + heads[2] + " missing\n"
        with patch.object(subprocess, "check_output", return_value=kinds), patch.object(subprocess, "run") as fetch:
            replay.fetch_heads("owner/repo", heads)
        fetch.assert_called_once()
        self.assertEqual(fetch.call_args.args[0][-3:], ["https://github.com/owner/repo.git", *heads[1:]])

    def test_missing_blob_does_not_emit_a_partial_window(self):
        rows = [pr(12, "abc", page([file("proofs/a.lean")])),
                pr(13, "def", page([file("proofs/b.lean")]))]
        with patch.object(replay, "pull_requests", return_value=rows), patch.object(replay, "fetch_heads"), \
             patch.object(subprocess, "check_output", side_effect=[b"first", subprocess.CalledProcessError(1, "git")]):
            out = io.StringIO()
            with self.assertRaises(subprocess.CalledProcessError):
                replay.collect("owner/repo", START, START, out)
            self.assertEqual(out.getvalue(), "")


if __name__ == "__main__":
    unittest.main()
