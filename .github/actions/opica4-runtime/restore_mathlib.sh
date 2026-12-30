#!/usr/bin/env bash
# Keep Lake in charge of the manifest. Retry only transient transport failures.
set -euo pipefail

pin=$(python3 -B - <<'PY'
import json, re
from pathlib import Path
package, = (p for p in json.loads(Path("lake-manifest.json").read_bytes())["packages"]
            if p["name"] == "mathlib" and p["type"] == "git")
if not re.fullmatch("[0-9a-f]{40}", package["rev"]):
    raise SystemExit("Expected a pinned Mathlib revision")
print(package["rev"])
PY
)
manifest=$(git hash-object lake-manifest.json)
logs=$(mktemp -d "$RUNNER_TEMP/mathlib-fetch.XXXXXXXX")
export GIT_HTTP_LOW_SPEED_LIMIT=1024 GIT_HTTP_LOW_SPEED_TIME=120

for attempt in 1 2 3; do
  log="$logs/attempt-$attempt.log"
  echo "Restoring Mathlib $pin (attempt $attempt of 3)"
  if lake exe cache get 2>&1 | tee "$log"; then
    test "$(git hash-object lake-manifest.json)" = "$manifest"
    test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$pin"
    exit 0
  else
    status=$?
  fi
  test "$(git hash-object lake-manifest.json)" = "$manifest"
  if [[ "$attempt" == 3 ]] || ! grep -Eiq \
    'early EOF|unexpected disconnect|connection (reset|timed out)|operation (timed out|too slow)|could not resolve host|temporary failure in name resolution|HTTP[^[:digit:]]*(429|50[0234])|returned error: (429|50[0234])|curl (18|28|56|92) ' "$log"; then
    exit "$status"
  fi
  sleep "$((attempt * 5))"
done
