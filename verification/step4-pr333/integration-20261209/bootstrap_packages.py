"""Acquire exact manifest revisions in a private stage; never run lake update.

Source authentication and dependency-object cache provenance are recorded
separately. --source-only supplies no objects for the independent rebuild lane.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stage", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--source-only", action="store_true")
    a = p.parse_args()
    stage, out = a.stage.resolve(), a.out.resolve()
    require(not out.exists(), "fresh package evidence directory required")
    require(stage not in out.parents and out != stage, "evidence must be outside stage")
    out.mkdir(parents=True)
    manifest_path = stage / "lake-manifest.json"
    before = manifest_path.read_bytes()
    manifest = json.loads(before)
    packages = manifest["packages"]
    require(len(packages) == len({x["name"] for x in packages}), "duplicate package")
    require(manifest.get("packagesDir") == ".lake/packages", "unexpected package destination")
    commands = []

    def run(label, argv, cwd):
        log = out / (label + ".log")
        with log.open("xb") as stream:
            code = subprocess.run(argv, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT).returncode
        commands.append({"argv": argv, "cwd": str(cwd), "exit_code": code,
                         "log": log.name, "sha256": digest(log)})
        (out / "commands.json").write_text(json.dumps(commands, indent=2) + "\n")
        require(code == 0, "package preparation failed: " + label)

    pins = []
    for package in packages:
        name, revision, url = package["name"], package["rev"], package["url"]
        require(package["type"] == "git" and re.fullmatch(r"[A-Za-z0-9_-]+", name), "invalid package")
        require(re.fullmatch(r"[0-9a-f]{40}", revision), "unfixed package revision")
        require(re.fullmatch(r"https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:\.git)?", url),
                "unreviewed package transport")
        target = stage / ".lake/packages" / name
        require(not target.exists(), "private package destination already exists: " + name)
        target.mkdir(parents=True)
        run(name + "-init", ["git", "init"], target)
        run(name + "-remote", ["git", "remote", "add", "origin", url], target)
        run(name + "-fetch", ["git", "fetch", "--depth", "1", "origin", revision], target)
        run(name + "-checkout", ["git", "checkout", "--detach", revision], target)
        got = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=target, text=True).strip()
        require(got == revision, "package pin differs")
        pins.append({"name": name, "commit": got,
                     "tree": subprocess.check_output(["git", "rev-parse", "HEAD^{tree}"], cwd=target, text=True).strip()})
    if not a.source_only:
        run("mathlib-cache", ["lake", "exe", "cache", "get", "Mathlib"], stage)
        probe = out / "MathlibImport.lean"
        probe.write_text("import Mathlib\n")
        run("mathlib-import", ["lake", "env", "lean", str(probe)], stage)
    require(manifest_path.read_bytes() == before, "package acquisition changed the locked manifest")
    for package in packages:
        target = stage / ".lake/packages" / package["name"]
        require(not subprocess.check_output(["git", "diff", "--name-only", "HEAD"], cwd=target),
                "tracked package source changed")
    receipt = {"schema": "PR333_PRIVATE_PACKAGE_PREPARATION_V1", "packages": pins,
               "manifest_sha256": hashlib.sha256(before).hexdigest(),
               "source_status": "EXACT_PINNED_REVISIONS", "objects": "ABSENT_FOR_REBUILD" if a.source_only else "FRESH_CACHE_ACQUISITION",
               "independently_authenticated_dependency_objects": False,
               "proof_acceptance": False}
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
