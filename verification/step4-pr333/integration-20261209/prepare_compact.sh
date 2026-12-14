#!/usr/bin/env bash
# Preserve the historical preparation inside disposable private Git metadata.
set -euo pipefail
stage=$1
out=$2
scratch=$3
test ! -e "$stage"
test ! -e "$out"
test ! -e "$scratch"
mkdir -p "$scratch"
RUNNER_TEMP="$scratch" bash verification/step4-pr333/qualify_s3_direct.sh prepare "$stage" "$out"
repair=verification/step4-pr333/r3-successor-source/apply_compact_sources.py
if test -f "$repair"; then
  python3 -B "$repair" --stage "$stage" --receipt "$out/s3-source.json"
fi
rmdir "$scratch"
