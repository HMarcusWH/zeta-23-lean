"""Same-run retained arithmetic objects for ordinary paper/shared stock lanes only.

A producer with an empty project build compiles LongForms and its dependencies.
No Step4, fixture, proof export or independent run may enter this transfer. The
workflow transports the exact manifest hash separately from the archive.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tarfile
import tempfile
import time

from closure_successor import sha256
from m36_policy import require
from replay_successor import direct_elaboration_profile, tracked_inventory
from s3_execution import identity, run, save, timing

ROOT = "Zeta23Arithmetic.New.Endgame.LongForms"
COMMAND = ["lake", "build", "+" + ROOT + ":olean"]
ELIGIBLE = {
    "paper": {"long", "selector", "prime", "normalization", "spectral", "completion", "covolume", "rebasing"},
    "shared": {"period", "coverage", "population", "attributed-completion", "attributed-population"},
}
MANIFEST = "retained-v1.json"
ARCHIVE = "retained-v1.tar.zst"
SUFFIXES = {
    "ir/": (".setup.json", ".c", ".c.hash"),
    "lib/lean/": (".trace", ".olean", ".ilean", ".olean.private", ".olean.server", ".ir"),
}


def retained_sources(stage):
    """Only allow the transitive retained source cone, never a project-wide snapshot."""
    pending, allowed = [ROOT], set()
    while pending:
        mod = pending.pop()
        path = mod.replace(".", "/")
        if path in allowed:
            continue
        require(mod.startswith("Zeta23Arithmetic.") and ".Research." not in mod
                and all(part.isidentifier() for part in mod.split(".")), "non-retained import: " + mod)
        body = (stage / (path + ".lean")).read_text()
        allowed.add(path)
        for line in re.findall(r"^(?:(?:public|private|meta) )?import[ \t]+([^\n]+)", body, re.M):
            pending.extend(m for m in line.partition("--")[0].split() if m.startswith("Zeta23"))
    return allowed


def allowed_files(sources):
    return {prefix + source + suffix + extra
            for source in sources for prefix, suffixes in SUFFIXES.items() for suffix in suffixes
            for extra in (("", ".hash") if prefix == "lib/lean/" else ("",))}


def fingerprint(stage, family, shared_group=None):
    require(family in ELIGIBLE and os.getenv("LAKE_ARTIFACT_CACHE") == "false", "ineligible stock stage")
    manifest = json.loads((stage / "lake-manifest.json").read_bytes())
    pins = {}
    for package in manifest["packages"]:
        name = package["name"]
        source = stage / ".lake/packages" / name
        rev = subprocess.check_output(["git", "-C", source, "rev-parse", "HEAD"], text=True).strip()
        require(rev == package["rev"] and name not in pins, "compact package differs: " + name)
        subprocess.run(["git", "-C", source, "diff", "--quiet", "HEAD", "--"], check=True)
        pins[name] = rev
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=stage, text=True).strip())
    inputs = {path: sha256(stage / path) for path in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}
    sources = tracked_inventory(stage)
    if shared_group is not None:
        # The generated driver and the independent fixtures are private to the
        # consumer. Authenticate them before comparing all original stage bytes.
        from qualify_shared import CONT, fixture, roots, source as path_for, verify_inputs
        _, fixtures = verify_inputs(stage, shared_group)
        imports = {m for _, m, _ in roots(shared_group)}
        for tag, data in fixtures.items():
            imports.update(re.findall(r"^import ([\w.]+)$", data.decode(), re.M))
            path = path_for(fixture(tag)).as_posix()
            require(sources.pop(path) == hashlib.sha256(data).hexdigest(), "independent fixture changed")
        driver = "".join(f"import {m}\n" for m in sorted(imports)).encode()
        key = path_for(CONT + "QualificationImports").as_posix()
        require(sources.pop(key) == hashlib.sha256(driver).hexdigest(), "shared imports changed")
    source = json.dumps(sources, sort_keys=True).encode()
    return {**identity(), "schema": "PR333_ORDINARY_RETAINED_V1", "family": family, "command": COMMAND,
            "source_sha256": hashlib.sha256(source).hexdigest(), "inputs": inputs, "pins": pins,
            "profile": direct_elaboration_profile("compact", (stage / "lakefile.toml").read_bytes()),
            "binaries": {tool: sha256(prefix / "bin" / tool) for tool in ("lake", "lean")},
            "platform": [platform.system(), platform.machine()], "proof_acceptance": False}


def inventory(build, allowed):
    records = {}
    for file in sorted(build.rglob("*")):
        require(not file.is_symlink(), "linked retained file")
        if file.is_dir():
            continue
        key = file.relative_to(build).as_posix()
        require(file.is_file() and key in allowed, "unexpected retained build product: " + key)
        records[key] = [file.stat().st_size, sha256(file)]
    require("lib/lean/" + ROOT.replace(".", "/") + ".olean" in records, "retained root absent")
    return records


def pack(build, dest, files):
    with (dest / ARCHIVE).open("xb") as target, subprocess.Popen(
            ["zstd", "-q", "-T2", "-3"], stdin=subprocess.PIPE, stdout=target) as compressor:
        with tarfile.open(fileobj=compressor.stdin, mode="w|") as archive:
            for name in sorted(files):
                archive.add(build / name, arcname=name, recursive=False)
        compressor.stdin.close()
        require(compressor.wait() == 0, "could not compress retained archive")


def unpack(build, archive, files, allowed):
    require(not build.exists() and not build.is_symlink(), "retained restore requires an empty destination")
    require(files and set(files) <= allowed, "non-retained file in inventory")
    build.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=build.parent) as temp:
        dest = Path(temp)
        seen = set()
        with subprocess.Popen(["zstd", "-qdc", archive], stdout=subprocess.PIPE) as decoder:
            with tarfile.open(fileobj=decoder.stdout, mode="r|") as tar:
                for member in tar:
                    key = member.name
                    require(key in files and key not in seen and member.isfile()
                            and member.size == files[key][0], "invalid retained archive member " + key)
                    seen.add(key)
                    path = dest / key
                    path.parent.mkdir(parents=True, exist_ok=True)
                    with tar.extractfile(member) as src, path.open("xb") as target:
                        shutil.copyfileobj(src, target)
                    require(sha256(path) == files[key][1], "retained content drift: " + key)
            require(not decoder.stdout.read().strip(b"\0") and decoder.wait() == 0, "trailing archive data")
        require(seen == set(files), "incomplete retained inventory")
        dest.rename(build)


def produce(stage, evidence, dest, family):
    from qualify_shared import toolchain
    build = stage / ".lake/build"
    require(not build.is_symlink() and not any(build.rglob("*.olean*")), "inherited project objects")
    receipt = json.loads((evidence / "s3-source.json").read_bytes())
    require(receipt == {**identity(), "sources": tracked_inventory(stage)}, "producer source drift")
    toolchain(stage, evidence)
    require(not any(build.rglob("*.olean*")), "toolchain populated project objects")
    before = fingerprint(stage, family)
    run(stage, evidence, "retained-long-forms", COMMAND)
    require(before == fingerprint(stage, family), "retained producer inputs changed")
    start = time.monotonic()
    files = inventory(build, allowed_files(retained_sources(stage)))
    dest.mkdir()
    pack(build, dest, files)
    archive = dest / ARCHIVE
    record = {"inputs": before, "files": files, "archive_sha256": sha256(archive),
              "archive_bytes": archive.stat().st_size, "log_sha256": sha256(evidence / "retained-long-forms.log")}
    save(dest / MANIFEST, record)
    shutil.copyfile(dest / MANIFEST, evidence / MANIFEST)
    timing(evidence, "package-retained", start, 0, files=len(files), archive_bytes=record["archive_bytes"])
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print("manifest=" + sha256(dest / MANIFEST), file=out)


def restore(stage, out, family, group):
    """Opt in only after the normal clean-stage, source and toolchain guards."""
    directory = os.getenv("STEP4_RETAINED_DIR")
    if not directory:
        return
    require(group in ELIGIBLE[family], "group must remain isolated")
    start = time.monotonic()
    dest, build = Path(directory), stage / ".lake/build"
    expected = os.environ["STEP4_RETAINED_MANIFEST"]
    require(sha256(dest / MANIFEST) == expected, "retained manifest differs from producer output")
    data = json.loads((dest / MANIFEST).read_bytes())
    require(data["inputs"] == fingerprint(stage, family, group if family == "shared" else None),
            "retained inputs differ")
    archive = dest / ARCHIVE
    require(archive.stat().st_size == data["archive_bytes"] and sha256(archive) == data["archive_sha256"],
            "retained archive differs")
    allowed = allowed_files(retained_sources(stage))
    if build.is_dir():
        require(not any(build.iterdir()), "unexpected files before transfer")
        build.rmdir()
    unpack(build, archive, data["files"], allowed)
    save(out / "retained-restore.json", {"inputs": data["inputs"], "manifest_sha256": expected,
         "archive_sha256": data["archive_sha256"], "files": len(data["files"]), "group": group})
    timing(out, "restore-retained", start, 0, archive_bytes=data["archive_bytes"])
    archive.unlink()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=ELIGIBLE)
    parser.add_argument("stage", type=Path)
    parser.add_argument("evidence", type=Path)
    parser.add_argument("dest", type=Path)
    args = parser.parse_args()
    produce(args.stage.resolve(), args.evidence.resolve(), args.dest.resolve(), args.family)
