"""Overlay the proposed Lean source on the exact compact stage for diagnostics."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


BASE = "699ae49d3838f555eeb4f687d1e083fa3cd5208c"
TREE = "b6d5947c0ad92a363ee392cb2a66bd9ddec444e7"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
REFACTORED = {
    "Zeta23/OPICARound4/ArithmeticFrontier/ZeroFreeFloor.lean",
    "Zeta23/OPICATerminal/DisplacementGrowth.lean",
    "Zeta23/OPICATerminal/LiteralEnergyGrowth.lean",
    "Zeta23/OPICATerminal/PowerDetectorSupply.lean",
}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def git(*args):
    return subprocess.check_output(["git", *args])


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def inventory(stage):
    result = {}
    for directory, dirs, files in os.walk(stage):
        dirs[:] = sorted(name for name in dirs if name != ".lake")
        for name in dirs + files:
            require(not (Path(directory) / name).is_symlink(), "symlink in effective source")
        for name in sorted(files):
            p = Path(directory) / name
            require(p.suffix not in {".olean", ".ilean", ".so", ".dll"},
                    f"compiled object in effective source: {p}")
            result[p.relative_to(stage).as_posix()] = sha(p.read_bytes())
    return result


def install_comparator(stage, head):
    source = Path("verification/native-three-proof/comparator")
    if not source.is_dir():
        return
    target = stage / "native_three_comparator"
    target.mkdir()
    for name in ("NativeWindowsSolution.lean", "NativeDisplacementSolution.lean",
                 "windows.json", "displacement.json"):
        path = source / name
        raw = git("show", f"{head}:{path.as_posix()}")
        require(path.read_bytes() == raw and not path.is_symlink(),
                f"uncommitted comparator input: {path}")
        (target / name).write_bytes(raw)
    with (stage / "lakefile.toml").open("ab") as config:
        for name in ("NativeWindowsSolution", "NativeDisplacementSolution"):
            config.write(f'\n[[lean_lib]]\nname = "{name}"\nsrcDir = "native_three_comparator"\n'.encode())


def main():
    phase, stage_arg, out_arg, head = sys.argv[1:]
    stage, out = Path(stage_arg), Path(out_arg)
    receipt = out / "frontier-source.json"
    require(git("rev-parse", "HEAD").decode().strip() == head, "wrong frontier head")
    if phase == "verify":
        locked = json.loads(receipt.read_bytes())
        compact = (out / "compact" / "source.json").read_bytes()
        from source_policy import integrated_source, NATIVE_STACK
        integrated = integrated_source(Path.cwd(), head)
        require(locked.get("projection_head") == (NATIVE_STACK if integrated is not None else None),
                "native projection identity changed")
        require(locked["schema"] == "NATIVE_RATE_TRANSFER_FRONTIER_V1" and locked["head"] == head
                and locked["tree"] == git("rev-parse", head + "^{tree}").decode().strip()
                and locked["compact_input_sha256"] == sha(compact)
                and locked["files"] == inventory(stage),
                "source after build differs from staged input")
        return
    require(phase == "prepare", "unknown frontier phase")
    require(git("rev-parse", BASE + "^{tree}").decode().strip() == TREE, "wrong compact tree")
    require(not git("status", "--porcelain", "--untracked-files=all"), "dirty checkout")
    subprocess.run(["git", "merge-base", "--is-ancestor", BASE, head], check=True)
    compact = (out / "compact" / "source.json").read_bytes()
    require(json.loads(compact)["head"] == BASE and json.loads(compact)["tree"] == TREE,
            "compact input receipt differs")
    from source_policy import integrated_source, NATIVE_STACK
    integrated = integrated_source(Path.cwd(), head)
    projection = NATIVE_STACK if integrated is not None else head
    changes = git("diff", "--name-status", "--no-renames", BASE, projection, "--", "Zeta23").decode()
    for row in changes.splitlines():
        status, name = row.split("\t")
        path = Path(name)
        require(not path.is_absolute() and ".." not in path.parts and path.suffix == ".lean",
                f"unsafe overlay path: {name}")
        mode = git("ls-tree", head, "--", name).split(None, 1)[0]
        require(mode == b"100644", f"unexpected source mode: {name}")
        raw = git("show", f"{projection}:{name}")
        require(git("show", f"{head}:{name}") == raw and path.read_bytes() == raw,
                f"projected source differs from integrated checkout: {name}")
        target = stage / path
        if status == "M":
            require(name in REFACTORED and target.read_bytes() == git("show", f"{BASE}:{name}"),
                    f"unreviewed or changed preimage: {name}")
        else:
            require(status == "A" and not target.exists(), f"unexpected source change: {name}")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
    install_comparator(stage, head)
    require((stage / "lean-toolchain").read_text().strip() == TOOLCHAIN, "wrong toolchain")
    packages = json.loads((stage / "lake-manifest.json").read_bytes())["packages"]
    require([p["rev"] for p in packages if p["name"] == "mathlib"] == [MATHLIB], "wrong Mathlib pin")
    data = {"schema": "NATIVE_RATE_TRANSFER_FRONTIER_V1", "head": head,
            "tree": git("rev-parse", head + "^{tree}").decode().strip(),
            "compact_input_sha256": sha(compact), "files": inventory(stage)}
    if integrated is not None:
        data["projection_head"] = projection
    receipt.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
