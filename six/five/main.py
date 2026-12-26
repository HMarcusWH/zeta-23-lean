#!/usr/bin/env python3
"""Stage and replay the five Lean 4.35.0 RH adapters from a single clean checkout.

The checkout supplies even the arithmetic sources. Only the two committed
4.35.0 compatibility manifests supply replacements. Original historical
verification scripts and historical receipts remain untouched.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import time

NS = "Zeta23.RHReference."
ROUTES = {
    "strict": ("CompactEnergyAdapter", "compact_literal_ramp_candidate"),
    "compact_windows": ("CompactWindowAdapter", "compact_windows"),
    "compact_displacement": ("CompactDisplacementAdapter", "compact_displacement"),
    "native_windows": ("NativeDirectWindowAdapter", "native_direct_windows"),
    "native_displacement": ("NativeDirectDisplacementAdapter", "native_direct_displacement"),
}
ROUTES = {key: (NS + mod, NS + "riemannHypothesis_" + thm)
          for key, (mod, thm) in ROUTES.items()}
TOOLCHAIN = "leanprover/lean4:v4.35.0"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


def git(*args):
    return subprocess.check_output(["git", *args]).decode().strip()


def select_routes(value):
    if value == "all":
        return list(ROUTES)
    aliases = {module: key for key, (module, _) in ROUTES.items()}
    keys = [aliases.get(k, k) for k in value.split(",")]
    require(len(keys) == len(set(keys)) and set(keys) <= ROUTES.keys(), "invalid --route")
    return keys


def prepare(stage, head, tree, epoch, native):
    strict = runpy.run_path("verification/opica-strict-step4/stage.py")
    compact = runpy.run_path("verification/compact-window/stage.py")
    records = git("ls-tree", "-r", "-z", head).rstrip("\0").split("\0")
    tracked = {}
    for record in records:
        meta, name = record.split("\t", 1)
        mode, kind, oid = meta.split()
        if (mode, kind) == ("100644", "blob"):
            tracked[name] = oid
        else:
            require(not name.startswith(("Zeta23/", "Zeta23Arithmetic/")), f"non-file: {name}")

    def committed(name):
        p = Path(name)
        require(name in tracked and not p.is_symlink(), f"untracked/symlink: {name}")
        raw = p.read_bytes()
        require(epoch["blob"](raw) == tracked[name], f"checkout differs from HEAD: {name}")
        return raw

    overlay_path = epoch["OVERLAY_PATH"]
    strict_path = strict["PREFIX"] + "SOURCE_POLICY.json"
    changes = json.loads(committed(overlay_path))["replacements"]
    extra = json.loads(committed(strict_path))["overlays"]
    require(len(changes) == 20 and len(extra) == 2, "unexpected compatibility manifest size")
    for dest, entry in extra.items():
        changes.append(dict(destination=dest, historical_git_blob=entry["original_git_blob"],
                            replacement_path=entry["path"], replacement_git_blob=entry["git_blob"]))
    replacements = {}
    for row in changes:
        dest, src = row["destination"], row["replacement_path"]
        require(dest.startswith("Zeta23/") and dest.endswith(".lean") and dest not in replacements
                and "/compatibility/lean-4.35.0/" in src
                and tracked[dest] == row["historical_git_blob"]
                and tracked[src] == row["replacement_git_blob"], f"overlay mismatch: {dest}")
        replacements[dest] = src
    sources = {p: replacements.get(p, p) for p in tracked if
               p == "Zeta23.lean" or p.startswith(("Zeta23/", "Zeta23Arithmetic/"))}
    for mod, _ in ROUTES.values():
        path = mod.replace(".", "/") + ".lean"
        require(sources[path] == path, f"endpoint overlay: {path}")

    base = epoch["V"]
    shared = {p: p for p in (
        "AuditSmoke.lean", "AuditSmokeFixtures.lean", "AuditArithmetic.lean",
        "AuditNativeFrontier.lean", "TypeSurface.lean", "comparator/Challenge/NativeRH.lean",
        "comparator/Solution/NativeRH.lean", "comparator/PrintAxioms/NativeRH.lean",
        "comparator/config-native-rh.json")}
    shared["Audit.lean"] = "AuditNativeTerminal.lean"
    for prefix, assets in ((base, shared), (strict["PREFIX"], strict["STAGE_ASSETS"]),
                           (compact["PREFIX"], compact["ASSETS"])):
        for src, dst in assets.items():
            require(dst not in sources and not Path(dst).is_absolute() and ".." not in Path(dst).parts,
                    f"invalid asset: {dst}")
            sources[dst] = prefix + src

    stage.mkdir(parents=True)
    for dest, src in sources.items():
        target = stage / dest
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(committed(src))

    manifest = json.loads(committed(base + "MATHLIB_MANIFEST.json"))
    manifest["name"] = "Zeta23"
    pins = {p["name"]: p["rev"] for p in manifest["packages"] if p["type"] == "git"}
    require(pins["mathlib"] == MATHLIB and len(pins) == len(manifest["packages"]), "package drift")
    (stage / "lake-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    (stage / "lean-toolchain").write_text(TOOLCHAIN + "\n")
    (stage / "lakefile.toml").write_text(epoch["CONFIG"] + strict["LAKE_CONFIG"] + compact["LAKE_CONFIG"])
    native["install_comparator"](stage, head)
    require((stage / "native_three_comparator/windows.json").is_file(), "missing comparator assets")
    return dict(schema="zeta23.main.lean435.source.v1", head=head, tree=tree, toolchain=TOOLCHAIN,
                packages=pins, overlays=changes, files=native["inventory"](stage),
                manifests={p: sha(Path(p)) for p in (overlay_path, strict_path)})


def build(stage, out, routes, source, replay=True):
    objects = stage / ".lake/build/lib/lean"
    require(not any(objects.rglob("*.olean")), "preexisting project objects")
    os.environ.update(LAKE_ARTIFACT_CACHE="false", LEAN_ABORT_ON_PANIC="1")
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=stage, text=True).strip()
    os.environ["PATH"] = str(Path(prefix) / "bin") + os.pathsep + os.environ["PATH"]
    version = subprocess.check_output(["lean", "--version"], cwd=stage, text=True).strip()
    commands = []

    def record(log, *args):
        path = out / (log + ".log")
        print("+", *args, flush=True)
        start = time.monotonic()
        with path.open("wb") as stream:
            proc = subprocess.Popen(args, cwd=stage, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            for line in proc.stdout:
                stream.write(line)
                if log == "build" or log.endswith("-axioms"):
                    sys.stdout.buffer.write(line)
                    sys.stdout.buffer.flush()
            code = proc.wait()
        commands.append(dict(command=list(args), seconds=round(time.monotonic() - start, 3),
                             exit_code=code, log=path.name, sha256=sha(path)))
        write_json(out / "lean-commands.json", commands)
        if code:
            subprocess.run(["tail", "-n", "30", path])
            raise RuntimeError(f"command failed ({code}): {args}")
        return path

    record("build", "lake", "build", *(ROUTES[k][0] for k in routes))
    if not replay:
        return
    for key in routes:
        module, theorem = ROUTES[key]
        check = out / (key + ".lean")
        check.write_text(f"import {module}\nexample : RiemannHypothesis := {theorem}\n"
                         f"#print axioms {theorem}\n")
        log = record(key + "-axioms", "lake", "env", "lean", "-R", str(out), str(check))
        names = re.findall(r"'" + re.escape(theorem) + r"' depends on axioms:\s*\[([^\]]*)\]",
                           log.read_text())
        require(len(names) == 1 and {s.strip() for s in names[0].split(",")} == AXIOMS,
                f"unexpected axioms: {names}")
        record(key + "-fresh", "lake", "env", "leanchecker", "--fresh", "--verbose", module)
        path = module.replace(".", "/")
        write_json(out / (key + "-lean.json"), dict(
            schema="zeta23.main.lean435.build.v1", head=source["head"], tree=source["tree"],
            module=module, theorem=theorem, type="RiemannHypothesis", axioms=sorted(AXIOMS),
            lean=version, source_sha256=source["files"][path + ".lean"],
            olean_sha256=sha(objects / (path + ".olean")), check_sha256=sha(check),
            stage_receipt_sha256=sha(out / "source.json"), commands=[commands[0], *commands[-2:]]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("prepare", "compile", "build", "verify"))
    parser.add_argument("--route", default="all")
    for arg in ("repo", "stage", "out"):
        parser.add_argument("--" + arg, required=True, type=lambda s: Path(s).resolve())
    parser.add_argument("--head", required=True)
    a = parser.parse_args()
    routes = select_routes(a.route)
    os.chdir(a.repo)
    require(git("rev-parse", "HEAD") == a.head, "checkout HEAD drift")
    require(not git("status", "--porcelain", "--untracked-files=no"), "dirty tracked checkout")
    tree = git("rev-parse", "HEAD^{tree}")
    sys.path.insert(0, str(a.repo / "verification/opica-native-terminal"))
    epoch = runpy.run_path("verification/opica-native-terminal/epoch.py")
    native = runpy.run_path("verification/native-three-proof/frontier.py")
    receipt = a.out / "source.json"
    if a.phase == "prepare":
        a.out.mkdir(parents=True, exist_ok=True)
        require(not receipt.exists(), "stale source receipt")
        write_json(receipt, prepare(a.stage, a.head, tree, epoch, native))
    else:
        source = json.loads(receipt.read_bytes())
        require((source["head"], source["tree"]) == (a.head, tree), "wrong receipt source")
        require(native["inventory"](a.stage) == source["files"], "effective source drift")
        epoch["pins"](a.stage)
        if a.phase in ("compile", "build"):
            build(a.stage, a.out, routes, source, replay=a.phase == "build")
            require(native["inventory"](a.stage) == source["files"], "source drift after build")
            epoch["pins"](a.stage)
    print("LEAN435", a.phase, "PASS", a.head, flush=True)


if __name__ == "__main__":
    main()

