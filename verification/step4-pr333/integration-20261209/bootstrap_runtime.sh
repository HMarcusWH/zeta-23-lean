#!/usr/bin/env bash
# Install into a new private directory and compare installed bytes to the pinned release.
set -euo pipefail
epoch=$1
dest=$2
case "$epoch" in
  compact)
    version=4.35.0
    digest=7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d
    ;;
  host)
    version=4.33.0-rc2
    digest=48010c7d6264dc992574e9b0e09ece1f9c648e8f5106066b2cdb6834a6a60a6c
    ;;
  *) exit 2 ;;
esac
if [ "$dest" = --pins ]; then
  printf 'archive=%s\n' "$digest"
  exit 0
fi
out=$3
repo=$(git rev-parse --show-toplevel)
test ! -e "$dest"
test ! -e "$out"
mkdir -p "$dest" "$out"
archive="${STEP4_RELEASE_DIR:-$dest}/lean-$version-linux.tar.zst"
test ! -L "$archive"
if ! test -f "$archive"; then
  curl --fail --location --retry 3 --output "$archive" \
    "https://github.com/leanprover/lean4/releases/download/v$version/lean-$version-linux.tar.zst"
fi
printf '%s  %s\n' "$digest" "$archive" | sha256sum --check
tar --zstd -xf "$archive" -C "$dest"
runtime="$dest/lean-$version-linux"
if [ "$epoch" = compact ]; then
  python3 -B "$repo/verification/step4-pr333/s4q-review-20261209/authenticate_pinned_lean.py" \
    --archive "$archive" --installed-root "$runtime" --out-dir "$out/authentication"
else
  python3 -B "$repo/verification/step4-pr333/integration-20261209/native/authenticate_runtime.py" \
    --archive "$archive" --installed-root "$runtime" --out "$out/authentication"
fi
"$runtime/bin/lean" --version | tee "$out/compiler.log"
printf '%s\n' "$runtime/bin" > "$out/bin-path.txt"
if [ -n "${GITHUB_PATH:-}" ]; then
  printf '%s\n' "$runtime/bin" >> "$GITHUB_PATH"
fi
# The authenticated member inventory and archive digest are retained above.
if [ -z "${STEP4_RELEASE_DIR:-}" ]; then rm -- "$archive"; fi
