#!/usr/bin/env bash
# Materialize the exact compiler epoch in an isolated worktree.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
repo="$(git rev-parse --show-toplevel)"
epoch="$1"
stage="$2"
out="$3"
mkdir -p "$out"
python "$repo/verification/step4-pr333/verify_contracts.py" > "$out/source.json"
case "$epoch" in
  generic|native)
    git worktree add --detach "$stage" "$(git rev-parse HEAD)"
    ;;
  compact|calibration)
    parent=4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af
    compact=699ae49d3838f555eeb4f687d1e083fa3cd5208c
    git worktree add --detach "$RUNNER_TEMP/step4-parent" "$parent"
    git worktree add --detach "$RUNNER_TEMP/step4-compact" "$compact"
    (
      cd "$RUNNER_TEMP/step4-compact"
      SOURCE_SHA="$compact" bash verification/compact-window/run.sh "$stage" "$out/compact" prepare
    )
    (
      cd "$RUNNER_TEMP/step4-parent"
      python verification/native-three-proof/source_policy.py "$parent"
      python verification/native-three-proof/frontier.py prepare "$stage" "$out" "$parent"
      python -B -m research.RHRC.integration.opica_round7_unified_compression.stage_overlay apply "$stage" "$out"
      python -B -m research.RHRC.integration.opica_round7_unified_compression.stage_overlay verify "$stage" "$out"
    )
    ;;
  *) exit 2 ;;
esac
python "$repo/verification/step4-pr333/replay.py" "$epoch" "$stage" "$out" prepare
