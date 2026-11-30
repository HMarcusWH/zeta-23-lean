#!/usr/bin/env bash
# PR #299 / b1320c9b reviewed SDK reclamation, only on disposable hosted Ubuntu.
set -euo pipefail
test "${RUNNER_OS:-}" = Linux
test "${RUNNER_ENVIRONMENT:-}" = github-hosted
. /etc/os-release
test "$ID" = ubuntu
case "$VERSION_ID" in 22.04|24.04) ;; *) exit 1;; esac
minutes="${1:?whole-job minutes}"
[[ "$minutes" =~ ^[0-9]+$ ]] && (( minutes >= 20 && minutes <= 360 ))
# Initialize before expensive setup/downloads. A reserve is not an extra CI hour.
printf 'R7_JOB_DEADLINE_UNIX=%s\nR7_JOB_RESERVE_SECONDS=900\n' "$(( $(date +%s) + minutes * 60 ))" >> "$GITHUB_ENV"
report_disk() {
  df -B1 -- "$GITHUB_WORKSPACE" "$RUNNER_TEMP"
  df -Pi -- "$GITHUB_WORKSPACE" "$RUNNER_TEMP"
}
trap 'status=$?; report_disk || true; exit "$status"' EXIT
report_disk
for sdk in /usr/local/lib/android /usr/share/dotnet; do
  if ! test -e "$sdk" && ! test -L "$sdk"; then continue; fi
  test -d "$sdk"
  test ! -L "$sdk"
  test "$(realpath -e -- "$sdk")" = "$sdk"
  for protected in "$GITHUB_WORKSPACE" "$RUNNER_TEMP" "$RUNNER_TOOL_CACHE" "$HOME"; do
    protected=$(realpath -e -- "$protected")
    case "$sdk/" in "$protected/"*) echo 'SDK overlaps protected path' >&2; exit 1;; esac
    case "$protected/" in "$sdk/"*) echo 'Protected path overlaps SDK' >&2; exit 1;; esac
  done
  if mountpoint -q -- "$sdk"; then echo 'Refusing SDK mount point' >&2; exit 1; fi
  du -sx --block-size=1 -- "$sdk"
  sudo rm -rf --one-file-system -- "$sdk"
  test ! -e "$sdk"
  test ! -L "$sdk"
done
