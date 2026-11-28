"""Overlay the proposed Lean source on the exact compact stage for diagnostics."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys


BASE = "699ae49d3838f555eeb4f687d1e083fa3cd5208c"
TREE = "b6d5947c0ad92a363ee392cb2a66bd9ddec444e7"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
REFACTORED = {
    "Zeta23/OPICARound4/ArithmeticFrontier/ZeroFreeFloor.lean",
    "Zeta23/ExceptionalZero/RHTerminalConfigAttempt.lean",
    "Zeta23/OPICATerminal/DisplacementGrowth.lean",
    "Zeta23/OPICATerminal/LiteralEnergyGrowth.lean",
    "Zeta23/RHReference/DirectDisplacementClosure.lean",
}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def git(*args):
    return subprocess.check_output(["git", *args])


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def inventory(stage):
    return {p.relative_to(stage).as_posix(): sha(p.read_bytes())
            for p in sorted(stage.rglob("*")) if p.is_file() and
            ".lake" not in p.relative_to(stage).parts}


def main():
    phase, stage_arg, out_arg, head = sys.argv[1:]
    stage, out = Path(stage_arg), Path(out_arg)
    receipt = out / "frontier-source.json"
    require(git("rev-parse", "HEAD").decode().strip() == head, "wrong frontier head")
    if phase == "verify":
        locked = json.loads(receipt.read_bytes())
        require(locked["head"] == head and locked["files"] == inventory(stage),
                "source after build differs from staged input")
        return
    require(phase == "prepare", "unknown frontier phase")
    require(git("rev-parse", BASE + "^{tree}").decode().strip() == TREE, "wrong compact tree")
    require(not git("status", "--porcelain", "--untracked-files=all"), "dirty checkout")
    subprocess.run(["git", "merge-base", "--is-ancestor", BASE, head], check=True)
    compact = (out / "compact" / "source.json").read_bytes()
    require(json.loads(compact)["head"] == BASE and json.loads(compact)["tree"] == TREE,
            "compact input receipt differs")
    changes = git("diff", "--name-status", "--no-renames", BASE, head, "--", "Zeta23").decode()
    for row in changes.splitlines():
        status, name = row.split("\t")
        path = Path(name)
        require(not path.is_absolute() and ".." not in path.parts and path.suffix == ".lean",
                f"unsafe overlay path: {name}")
        mode = git("ls-tree", head, "--", name).split(None, 1)[0]
        require(mode == b"100644", f"unexpected source mode: {name}")
        raw = git("show", f"{head}:{name}")
        require(path.read_bytes() == raw, f"working source differs: {name}")
        target = stage / path
        if status == "M":
            require(name in REFACTORED and target.read_bytes() == git("show", f"{BASE}:{name}"),
                    f"unreviewed or changed preimage: {name}")
        else:
            require(status == "A" and not target.exists(), f"unexpected source change: {name}")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
    require((stage / "lean-toolchain").read_text().strip() == TOOLCHAIN, "wrong toolchain")
    packages = json.loads((stage / "lake-manifest.json").read_bytes())["packages"]
    require([p["rev"] for p in packages if p["name"] == "mathlib"] == [MATHLIB], "wrong Mathlib pin")
    data = {"schema": "NATIVE_RATE_TRANSFER_FRONTIER_V1", "head": head,
            "tree": git("rev-parse", head + "^{tree}").decode().strip(),
            "compact_input_sha256": sha(compact), "files": inventory(stage)}
    receipt.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
