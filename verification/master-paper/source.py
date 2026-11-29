"""Authenticate the additive master-paper proof stack and record its exact source."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


PARENT = "088b0d2cd35d014a21f69825a15820285a497456"
PARENT_TREE = "13bb9b62318930be962e78f3aaed383dfcc0407d"
MATH = {
    "Zeta23/OPICATerminal/Analytic/GeneralPositiveEnergyWindow.lean",
    "Zeta23/OPICATerminal/Analytic/GeneralPositiveEnergySharpness.lean",
    "Zeta23/OPICATerminal/Analytic/LiteralRampBound/ExponentialAutocorrelation.lean",
    "Zeta23/OPICATerminal/Analytic/Weighted/GeneralWeightedGrowth.lean",
    "Zeta23/OPICATerminal/Analytic/Weighted/GeneralWeightedArithmeticUpper.lean",
    "Zeta23/OPICATerminal/Analytic/Weighted/RegionalDisplacement.lean",
    "Zeta23/OPICATerminal/Analytic/Weighted/WeightedEnergyInvariant.lean",
    "Zeta23/RHReference/NativeDirect/GeneralizedRateTransfer.lean",
    "Zeta23/RHReference/NativeDirect/GeneralizedLiteralRateTransfer.lean",
    "Zeta23/RHReference/NativeDirect/GeneralizedWindowSupply.lean",
}
REPAIR = {
    ".github/workflows/compact-window-review.yml":
        "58defbc9099c5a2ec11f684f892edf8f8e5c5077",
    "Zeta23/OPICATerminal/Analytic/Weighted/PolarToPoleData.lean":
        "9142ce2f7ebc550d425d2246ccbdd2d717e2ee65",
}
SUPPORT = {
    ".github/workflows/master-paper-generalizations.yml",
    "docs/master-paper-generalizations.md",
    "verification/master-paper/GeneralizedAudit.lean",
    "verification/master-paper/GeneralizedExpected.lean",
    "verification/master-paper/ROOTS.json",
    "verification/master-paper/check_audit.py",
    "verification/master-paper/source.py",
}


def git(*args):
    return subprocess.check_output(
        ["git", "--no-replace-objects", *args],
        env={**os.environ, "GIT_NO_LAZY_FETCH": "1"},
    )


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main(head, output):
    require(git("rev-parse", "HEAD").decode().strip() == head, "wrong candidate head")
    require(git("rev-parse", PARENT + "^{tree}").decode().strip() == PARENT_TREE,
            "wrong pinned native proof tree")
    git("merge-base", "--is-ancestor", PARENT, head)
    require(not git("status", "--porcelain", "--untracked-files=all"),
            "source checkout must be clean")
    delta = set(git("diff", "--name-status", "--no-renames", PARENT, head).decode().splitlines())
    require(delta == ({"A\t" + name for name in MATH | SUPPORT}
                      | {"M\t" + name for name in REPAIR}),
            "unexpected, missing or changed path in the manuscript proof overlay")
    files = {}
    for name in sorted(MATH | SUPPORT | REPAIR.keys()):
        path = Path(name)
        require(not path.is_symlink() and not any(p.is_symlink() for p in path.parents),
                "symlink in proof input: " + name)
        row = git("ls-tree", head, "--", name).decode().split("\t")[0].split()
        require(len(row) == 3 and row[:2] == ["100644", "blob"], "unexpected mode: " + name)
        if name in REPAIR:
            before = git("ls-tree", PARENT, "--", name).decode().split("\t")[0].split()
            require(before == ["100644", "blob", REPAIR[name]], "unexpected repair preimage")
        blob = git("show", head + ":" + name)
        require(path.read_bytes() == blob, "working proof input differs: " + name)
        files[name] = {"git_blob": row[2], "sha256": hashlib.sha256(blob).hexdigest()}
    data = {
        "schema": "MASTER_PAPER_GENERALIZED_SOURCE_V1",
        "head": head,
        "tree": git("rev-parse", head + "^{tree}").decode().strip(),
        "parent": PARENT,
        "parent_tree": PARENT_TREE,
        "run": os.environ.get("GITHUB_RUN_ID"),
        "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "lean_modules": [name.removesuffix(".lean").replace("/", ".") for name in sorted(MATH)],
        "files": files,
    }
    Path(output).write_text(json.dumps(data, sort_keys=True, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main(*sys.argv[1:])
