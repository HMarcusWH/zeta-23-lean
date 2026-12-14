#!/usr/bin/env bash
# Preserve the original per-target receipt while sharing Lake startup and its DAG.
set -euo pipefail
receipt=$1
shift
(( $# > 0 )) || { echo "Empty target group" >&2; exit 2; }
: > "$receipt"
if lake build "$@"; then
  printf '%s PASS\n' "$@" | tee -a "$receipt"
  exit 0
fi
# The failed batch is still a failure. Individual retries expose every bad target.
echo '::error::Grouped build failed. Retrying targets to collect diagnostics.'
for target in "$@"; do
  if lake build "$target"; then
    echo "$target PASS" | tee -a "$receipt"
  else
    echo "$target FAIL" | tee -a "$receipt"
  fi
done
exit 1
