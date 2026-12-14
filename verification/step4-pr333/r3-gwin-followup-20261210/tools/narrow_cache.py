#!/usr/bin/env python3
"""Acquire and authenticate a narrow official Mathlib cache without rebuilding it.

No proof acceptance is inferred. Existing cache objects are never overwritten;
read-only peers are reused only after comparison with freshly unpacked bytes.
All writable directories must be explicitly supplied by the calling worker.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def identity(path):
    path = Path(path)
    return {"path": str(path), "bytes": path.stat().st_size, "sha256": sha(path)}


def save(path, value):
    with Path(path).open("x") as stream:
        json.dump(value, stream, sort_keys=True, indent=2)
        stream.write("\n")


def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args]).decode().strip()


def acquire(args):
    source, runtime = args.source.resolve(), args.runtime.resolve()
    require(git(source, "rev-parse", "HEAD") == args.source_commit, "Mathlib HEAD differs from pin")
    require(not git(source, "diff", "--name-only", "HEAD", "--", "Mathlib", "Cache", "lake-manifest.json", "lean-toolchain"),
            "tracked cache/source inputs differ from pinned commit")
    require(sha(runtime / "bin/lean") == args.lean_sha256, "Lean binary differs from authenticated runtime")
    manifest_path = source / "lake-manifest.json"
    manifest = json.loads(manifest_path.read_text())
    packages = []
    for package in manifest["packages"]:
        if package.get("type") != "git":
            continue
        path = source / ".lake/packages" / package["name"]
        require(git(path, "rev-parse", "HEAD") == package["rev"], "package revision differs: " + package["name"])
        require(not git(path, "diff", "--name-only", "HEAD", "--", "*.lean", "lake-manifest.json", "lean-toolchain"),
                "package source modified: " + package["name"])
        packages.append({"name": package["name"], "revision": package["rev"], "path": str(path)})
    modules = [line.strip() for line in args.modules.read_text().splitlines() if line.strip()]
    require(modules and all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", m) for m in modules), "invalid module list")
    args.archives.mkdir(parents=True, exist_ok=True)
    args.evidence.mkdir(parents=True, exist_ok=False)
    executable = source / ".lake/build/bin/cache"
    env = dict(os.environ)
    env["PATH"] = str(runtime / "bin") + os.pathsep + env.get("PATH", "")
    env["MATHLIB_CACHE_DIR"] = str(args.archives.resolve())
    env["LEAN_SRC_PATH"] = os.pathsep.join(map(str, [source, *[Path(p["path"]) for p in packages], runtime / "src/lean"]))
    argv = [str(executable), "--repo=leanprover-community/mathlib4", "get-", *modules]
    receipt = {"operation": "official-cache-download-only", "argv": argv, "cwd": str(source),
               "environment": {key: env[key] for key in ("PATH", "MATHLIB_CACHE_DIR", "LEAN_SRC_PATH")},
               "source_commit": args.source_commit, "manifest": identity(manifest_path), "packages": packages,
               "runtime_lean": identity(runtime / "bin/lean"), "cache_executable": identity(executable),
               "requested_modules": modules, "independent_source_rebuild": False, "proof_acceptance": False}
    save(args.evidence / "inputs.json", receipt)
    start = time.monotonic()
    with (args.evidence / "download.log").open("x") as log:
        result = subprocess.run(argv, cwd=source, env=env, stdout=log, stderr=subprocess.STDOUT, timeout=args.timeout)
    receipt.update(exit_code=result.returncode, seconds=time.monotonic() - start,
                   archives=[identity(p) for p in sorted(args.archives.glob("*.ltar"))])
    save(args.evidence / "download.json", receipt)
    require(result.returncode == 0, "official cache download failed; see recorded log")
    print(json.dumps({"status": "DOWNLOADED_NOT_EXTRACTED", "archives": len(receipt["archives"])}), flush=True)


def extract(args):
    require(args.leantar.is_file(), "leantar is absent")
    require(sha(args.leantar) == args.leantar_sha256, "leantar differs from pin")
    archives = sorted(args.archives.resolve().glob("*.ltar"))
    require(archives, "no .ltar archives")
    require(all(re.fullmatch(r"[a-f0-9]{16}\.ltar", a.name) for a in archives), "unexpected archive name")
    target = args.destination.absolute()
    require(not target.is_symlink(), "destination root may not be a symlink")
    target.mkdir(parents=True, exist_ok=True)
    args.work.mkdir(parents=True, exist_ok=True)
    args.evidence.mkdir(parents=True, exist_ok=False)
    peers = [p.resolve() for p in args.peer]
    require(all(p != target.resolve() for p in peers), "destination cannot also be a peer")
    receipt = {"status": "RUNNING", "operation": "official-cache-byte-authentication", "archive_count": 0,
               "object_count": 0, "new_owned_bytes": 0, "existing_identical": 0, "new_reused": 0,
               "skipped_native_bytes": 0, "leantar": identity(args.leantar), "destination": str(target),
               "peers": list(map(str, peers)), "delete_archives_after_validation": args.delete_archives,
               "reserve_bytes": args.reserve_mib * 1024**2, "independent_source_rebuild": False,
               "proof_acceptance": False, "script": identity(Path(__file__))}
    save(args.evidence / "inputs.json", receipt)
    start = time.monotonic()
    try:
        with gzip.open(args.evidence / "archive-bindings.jsonl.gz", "xt") as archive_log, \
             gzip.open(args.evidence / "object-bindings.jsonl.gz", "xt") as object_log, \
             (args.evidence / "leantar.log").open("x") as log:
            for index, archive in enumerate(archives):
                free = shutil.disk_usage(args.work).free
                require(free > receipt["reserve_bytes"], "free space below declared extraction reserve")
                archive_row = identity(archive)
                with tempfile.TemporaryDirectory(prefix="narrow-unpack-", dir=args.work) as temporary:
                    base = Path(temporary)
                    run = subprocess.run([str(args.leantar.resolve()), "--jobs", "1", "-x", str(archive)],
                                         cwd=base, stdout=log, stderr=subprocess.STDOUT, timeout=args.timeout)
                    require(run.returncode == 0, "leantar failed for " + archive.name)
                    archive_row["kept_objects"] = 0
                    for path in sorted(base.rglob("*")):
                        require(not path.is_symlink(), "unexpected archive symlink: " + str(path))
                        if not path.is_file():
                            continue
                        rel = path.relative_to(base)
                        require(".." not in rel.parts and not rel.is_absolute(), "invalid archive path")
                        keep = "lib/lean/" in rel.as_posix() or path.name.endswith(".trace")
                        if not keep:
                            receipt["skipped_native_bytes"] += path.stat().st_size
                            continue
                        destination = target / rel
                        # The cache layout may contain file symlinks, never directory symlinks.
                        require(not any(p.is_symlink() for p in destination.parents if p != target.parent),
                                "destination parent symlink")
                        destination.parent.mkdir(parents=True, exist_ok=True)
                        size, digest = path.stat().st_size, sha(path)
                        row = {"path": rel.as_posix(), "bytes": size, "sha256": digest, "archive": archive.name}
                        if destination.exists() or destination.is_symlink():
                            require(destination.is_file() and destination.stat().st_size == size and sha(destination) == digest,
                                    "existing cache differs: " + str(rel))
                            row.update(storage="existing-identical", target=str(destination.resolve()))
                            receipt["existing_identical"] += 1
                        else:
                            peer = next((p / rel for p in peers if (p / rel).is_file() and
                                         (p / rel).stat().st_size == size and sha(p / rel) == digest), None)
                            if peer is not None:
                                destination.symlink_to(peer)
                                row.update(storage="authenticated-peer-symlink", target=str(peer))
                                receipt["new_reused"] += 1
                            else:
                                shutil.move(path, destination)
                                row.update(storage="owned-cache-object", target=None)
                                receipt["new_owned_bytes"] += size
                        object_log.write(json.dumps(row, sort_keys=True) + "\n")
                        receipt["object_count"] += 1
                        archive_row["kept_objects"] += 1
                archive_log.write(json.dumps(archive_row, sort_keys=True) + "\n")
                archive_log.flush()
                object_log.flush()
                if args.delete_archives:
                    archive.unlink()
                receipt["archive_count"] += 1
                if index % 100 == 0:
                    print(json.dumps({"archives": index + 1, "objects": receipt["object_count"],
                                      "new_owned_bytes": receipt["new_owned_bytes"],
                                      "free_bytes": shutil.disk_usage(args.work).free}), flush=True)
        receipt["status"] = "PINNED_CACHE_EXTRACTED_AND_BYTE_AUTHENTICATED"
    except BaseException as error:
        receipt.update(status="INCOMPLETE", error=repr(error))
        raise
    finally:
        receipt["seconds"] = time.monotonic() - start
        save(args.evidence / "receipt.json", receipt)
        print(json.dumps(receipt), flush=True)


def verify(args):
    count = 0
    with gzip.open(args.bindings, "rt") as stream:
        for line in stream:
            row = json.loads(line)
            path = args.destination / row["path"]
            require(path.is_file() and path.stat().st_size == row["bytes"] and sha(path) == row["sha256"],
                    "authenticated object changed: " + str(path))
            count += 1
    print(json.dumps({"status": "CACHE_BINDINGS_REVALIDATED", "objects": count,
                      "independent_source_rebuild": False, "proof_acceptance": False}), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="operation", required=True)
    get = sub.add_parser("acquire")
    for key in ("source", "runtime", "modules", "archives", "evidence"):
        get.add_argument("--" + key, type=Path, required=True)
    get.add_argument("--source-commit", required=True)
    get.add_argument("--lean-sha256", required=True)
    get.add_argument("--timeout", type=int, default=600)
    unpack = sub.add_parser("extract")
    for key in ("leantar", "archives", "destination", "work", "evidence"):
        unpack.add_argument("--" + key, type=Path, required=True)
    unpack.add_argument("--leantar-sha256", required=True)
    unpack.add_argument("--peer", type=Path, action="append", default=[])
    unpack.add_argument("--delete-archives", action="store_true")
    unpack.add_argument("--reserve-mib", type=int, default=64)
    unpack.add_argument("--timeout", type=int, default=120)
    check = sub.add_parser("verify")
    check.add_argument("--bindings", type=Path, required=True)
    check.add_argument("--destination", type=Path, required=True)
    args = parser.parse_args()
    {"acquire": acquire, "extract": extract, "verify": verify}[args.operation](args)


if __name__ == "__main__":
    main()
