#!/usr/bin/env bash
set -euo pipefail
exec python3 -B "$GITHUB_WORKSPACE/harness/six/five/main.py" "$1" \
  --repo "$GITHUB_WORKSPACE/source" --head "$SOURCE" --route "$ROUTE" \
  --stage "$RUNNER_TEMP/native_epoch" --out "$RUNNER_TEMP/evidence"
