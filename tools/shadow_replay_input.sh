#!/usr/bin/env bash
# Write historical PR submissions as JSON lines for tools/shadow_replay.mjs.
# Contents come from the PR revision GitHub exposes when collected. A later edit may postdate filing.
# Run in a repository clone with gh authenticated. Dates are inclusive at GitHub's one-second resolution.
#   tools/shadow_replay_input.sh 2026-11-30T00:00:00Z 2026-11-30T06:00:00Z > submissions.jsonl
exec python3 -I "$(dirname "$0")/shadow_replay_input.py" "$@"
