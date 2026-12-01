#!/usr/bin/env bash
# Existing production OPICA worker constraints, applied to the R7 successor.
set -euo pipefail
phase="${1:?phase}"; stage="${2:?stage}"; target="${3:-calibration}"
test "${RUNNER_OS:-}" = Linux
test "${RUNNER_ENVIRONMENT:-}" = github-hosted
test "$(id -u)" -ne 0
# Keep the established Ubuntu 24.04 package sources for normal workers.
# The Ubuntu 22.04 comparator job provisions its own pinned environment.
if [[ "$phase" != recompose ]] && ! test -x /usr/bin/bwrap; then
  if test -s /etc/apt/sources.list.d/ubuntu.sources; then
  test -s /etc/apt/sources.list.d/ubuntu.sources
  ubuntu_sources=(-o Dir::Etc::sourcelist=/etc/apt/sources.list.d/ubuntu.sources -o Dir::Etc::sourceparts=-)
  sudo apt-get "${ubuntu_sources[@]}" update --error-on=any --no-list-cleanup -qq
  sudo apt-get "${ubuntu_sources[@]}" install -y bubblewrap util-linux
  else
    . /etc/os-release
    test "$ID" = ubuntu && test "$VERSION_ID" = 22.04
    sudo apt-get update -qq
    sudo apt-get install -y bubblewrap util-linux
  fi
fi
test -x /usr/bin/bwrap
test -x /usr/bin/prlimit
if test -e /proc/sys/kernel/apparmor_restrict_unprivileged_userns; then
  sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0
fi
native="$(mktemp -d "$RUNNER_TEMP/r7-native.XXXXXX")"
mounted=0
cleanup() {
  status=$?
  if (( mounted )); then
    sudo umount "$native" || exit 1
  fi
  rmdir "$native" || exit 1
  exit "$status"
}
trap cleanup EXIT
sudo mount -t tmpfs -o size=4G,nosuid,nodev tmpfs "$native"
mounted=1
sudo chown "$(id -u):$(id -g)" "$native"
python_bin="$(command -v python)"
case "$phase" in
  preflight)
    module=research.RHRC.integration.opica_round7_unified_compression.preflight
    args=("$stage" "$RUNNER_TEMP/r7-preflight" "$native")
    limit=2400
    ;;
  campaign)
    module=research.RHRC.integration.opica_round7_unified_compression.research_controller
    args=("$stage" "$RUNNER_TEMP/result/r7-stage.json" "$RUNNER_TEMP/r7-products" "$RUNNER_TEMP/r7-execution" "$native" "$target")
    limit=9600
    ;;
  generation)
    module=research.RHRC.integration.opica_round7_unified_compression.research_controller
    products="${4:?generation products}"; result="${5:?generation result}"
    case "$products" in "$RUNNER_TEMP"/*) ;; *) exit 2;; esac
    case "$result" in "$RUNNER_TEMP"/*) ;; *) exit 2;; esac
    args=("$stage" "$RUNNER_TEMP/result/r7-stage.json" "$products" "$result" "$native" "$target")
    limit=1800
    ;;
  recompose)
    module=research.RHRC.integration.opica_round7_unified_compression.recursive_stock
    wall="${4:?wall seconds}"
    [[ "$wall" =~ ^[0-9]+$ ]] && (( wall > 0 && wall <= 240 ))
    args=("$stage" "$target" "$native" "$wall" "${5:-OpicaAttempt}")
    limit=$(( wall + 300 ))
    ;;
  *) exit 2;;
esac
if [[ -n "${R7_JOB_DEADLINE_UNIX:-}" ]]; then
  remaining=$(( R7_JOB_DEADLINE_UNIX - $(date +%s) - ${R7_JOB_RESERVE_SECONDS:-900} ))
  (( remaining > 0 ))
  if (( limit > remaining )); then limit=$remaining; fi
fi
sudo systemd-run --wait --pipe --collect --unit="opica-r7-$phase-$GITHUB_RUN_ID-$GITHUB_RUN_ATTEMPT-$(basename "$native").service" \
  --uid="$(id -u)" --gid="$(id -g)" \
  -p MemoryMax=4294967296 -p MemorySwapMax=0 -p TasksMax=64 -p CPUQuota=200% \
  -p "RuntimeMaxSec=$limit" -p "WorkingDirectory=$PWD" /usr/bin/env \
  "PATH=$PATH" "HOME=$HOME" PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=2 \
  "GITHUB_RUN_ID=$GITHUB_RUN_ID" "GITHUB_RUN_ATTEMPT=$GITHUB_RUN_ATTEMPT" \
  "R7_CANARY=${R7_CANARY:-0}" "GITHUB_ACTIONS=${GITHUB_ACTIONS:-}" "R7_JOB_DEADLINE_UNIX=${R7_JOB_DEADLINE_UNIX:-}" \
  "R7_JOB_RESERVE_SECONDS=${R7_JOB_RESERVE_SECONDS:-900}" \
  "$python_bin" -B -m "$module" "${args[@]}"
