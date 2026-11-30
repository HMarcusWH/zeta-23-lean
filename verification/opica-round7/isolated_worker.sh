#!/usr/bin/env bash
# Existing production OPICA worker constraints, applied to the R7 successor.
set -euo pipefail
phase="${1:?phase}"; stage="${2:?stage}"; target="${3:-calibration}"
test "${RUNNER_OS:-}" = Linux
test "${RUNNER_ENVIRONMENT:-}" = github-hosted
test "$(id -u)" -ne 0
test -s /etc/apt/sources.list.d/ubuntu.sources
ubuntu_sources=(-o Dir::Etc::sourcelist=/etc/apt/sources.list.d/ubuntu.sources -o Dir::Etc::sourceparts=-)
sudo apt-get "${ubuntu_sources[@]}" update --error-on=any --no-list-cleanup -qq
sudo apt-get "${ubuntu_sources[@]}" install -y bubblewrap util-linux
sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0
native="$RUNNER_TEMP/r7-native"
mkdir "$native"
sudo mount -t tmpfs -o size=4G,nosuid,nodev tmpfs "$native"
sudo chown "$(id -u):$(id -g)" "$native"
trap 'sudo umount "$native"' EXIT
python_bin="$(command -v python)"
case "$phase" in
  preflight)
    module=research.RHRC.integration.opica_round7_unified_compression.preflight
    args=("$stage" "$RUNNER_TEMP/r7-preflight" "$native")
    limit=2400
    ;;
  campaign)
    module=research.RHRC.integration.opica_round7_unified_compression.research_controller
    args=("$stage" "$RUNNER_TEMP/result/frontier-source.json" "$RUNNER_TEMP/r7-products" "$RUNNER_TEMP/r7-execution" "$native" "$target")
    limit=9600
    ;;
  *) exit 2;;
esac
sudo systemd-run --wait --pipe --collect --unit="opica-r7-$phase-$GITHUB_RUN_ID-$GITHUB_RUN_ATTEMPT" \
  --uid="$(id -u)" --gid="$(id -g)" \
  -p MemoryMax=4294967296 -p MemorySwapMax=0 -p TasksMax=64 -p CPUQuota=200% \
  -p "RuntimeMaxSec=$limit" -p "WorkingDirectory=$PWD" /usr/bin/env \
  "PATH=$PATH" "HOME=$HOME" PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=2 \
  "GITHUB_RUN_ID=$GITHUB_RUN_ID" "GITHUB_RUN_ATTEMPT=$GITHUB_RUN_ATTEMPT" \
  "$python_bin" -B -m "$module" "${args[@]}"
