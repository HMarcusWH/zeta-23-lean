"""Permit a source-only result only for an unchanged Permansson dependency closure."""

from __future__ import annotations

from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess

# Theorem31 imports GeneralFramework, whose four imports are all Mathlib
# (CompProd, MapComap, Traj, FiniteDimensionalLaws). Recheck the closure
# before updating these hashes. A new source revision defaults to a full run.
SOURCES = {
    "Zeta23/Permansson/Theorem31.lean": "5d1afcdcc9e6d3c400d84b3620ac41f8a3f619504d29469f3298c4b19b9eccba",
    "Zeta23/Permansson/GeneralFramework.lean": "2cae02af621179782cad4636358e19b9af62302021b7a1eb6c9c15947bdef959",
}
INPUTS = {
    "lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json",
    "AGENTS.md", ".gitattributes", ".gitmodules", ".github/workflows/permansson-formal.yml",
}
PREFIXES = ("Zeta23/Permansson/", ".github/actions/", "verification/step4-pr333/ci/",
            ".lake/", "Mathlib/", "Lean/", "Init/", "Std/")


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", "--no-replace-objects", *args])


def disposition(event: str, base: str, head: str, merge: str) -> str:
    if event != "pull_request" or not all(re.fullmatch("[0-9a-f]{40}", x) for x in (base, head, merge)):
        return "full"
    # The runner checks out the synthetic merge. Compare its entire tree to
    # the exact base, including deleted paths and both sides of renames.
    if git("show", "-s", "--format=%H %P", "HEAD").decode().split() != [merge, base, head]:
        return "full"
    diff = git("diff", "--no-ext-diff", "--no-renames", "--name-only", "-z", base, merge, "--")
    for path in diff.decode().split("\0"):
        if path in INPUTS or path.startswith(PREFIXES):
            return "full"
    for path, digest in SOURCES.items():
        source = Path(path)
        if source.is_symlink() or sha256(source.read_bytes()).hexdigest() != digest:
            return "full"
    return "verified-unchanged"


if __name__ == "__main__":
    try:
        result = disposition(os.environ["GITHUB_EVENT_NAME"], os.environ.get("BASE_SHA", ""),
                             os.environ.get("HEAD_SHA", ""), os.environ["GITHUB_SHA"])
    except (OSError, UnicodeError, subprocess.CalledProcessError):
        result = "full"
    print(f"Permansson dependency check = {result}")
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
        print(f"scope={result}", file=output)
