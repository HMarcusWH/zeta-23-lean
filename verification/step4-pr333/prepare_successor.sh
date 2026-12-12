#!/usr/bin/env bash
# Materialize the exact compiler epoch in an isolated worktree.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
repo="$(git rev-parse --show-toplevel)"
head="$(git -C "$repo" rev-parse HEAD)"
epoch="$1"
stage="$2"
out="$3"
mkdir -p "$out"

case "$epoch" in
  generic|native)
    git -C "$repo" worktree add --detach "$stage" "$head"
    ;;
  compact|calibration)
    parent=4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af
    compact=699ae49d3838f555eeb4f687d1e083fa3cd5208c
    staging="$(mktemp -d "${RUNNER_TEMP:-/tmp}/step4-sources.XXXXXXXX")"
    git -C "$repo" worktree add --detach "$staging/parent" "$parent"
    git -C "$repo" worktree add --detach "$staging/compact" "$compact"
    (
      cd "$staging/compact"
      SOURCE_SHA="$compact" bash verification/compact-window/run.sh "$stage" "$out/compact" prepare
    )
    (
      cd "$staging/parent"
      python3 verification/native-three-proof/source_policy.py "$parent"
      python3 verification/native-three-proof/frontier.py prepare "$stage" "$out" "$parent"
      python3 -B -m research.RHRC.integration.opica_round7_unified_compression.stage_overlay apply "$stage" "$out"
      python3 -B -m research.RHRC.integration.opica_round7_unified_compression.stage_overlay verify "$stage" "$out"
    )
    ;;
  *)
    printf 'Unknown Step 4 epoch: %s\n' "$epoch" >&2
    exit 2
    ;;
esac
python3 "$repo/verification/step4-pr333/replay_successor.py" "$epoch" "$stage" "$out" prepare
