#!/usr/bin/env python3
"""Authenticate selected installed Lean 4.35.0 runtime bytes; never extract or run them.

The official compressed archive is hashed in full before any member is trusted.
Tar and zstd are then read as streams. A second decompression pass is used only
if a selected archive link refers to an otherwise unselected regular file.

Coverage: every non-directory member below bin; shared libraries below lib;
all .olean, .olean.private, .olean.server, .ir and .ir.sig files below lib/lean.
Static libraries, C sources and headers are outside this comparison profile.
Symlink text and resolved contents must both match. An archive regular file
must be installed as a regular file; storage-layout substitutions fail closed.

No subprocess, extraction, installation, build, network request, or mutation of
the archive/toolchain is performed. Only the chosen output directory is written.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import posixpath
import stat
import sys
import tarfile
import time
from datetime import datetime, timezone

import zstandard


ARCHIVE_ROOT = "lean-4.35.0-linux"
ARCHIVE_BYTES = 594481375
ARCHIVE_SHA256 = "7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d"
RELEASE_URL = "https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst"
RELEASE_METADATA_URL = "https://api.github.com/repos/leanprover/lean4/releases/tags/v4.35.0"
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
NANODA_COMMIT = "3a2407216ee84a75f9e1aead6803d0578be06ae7"
PROFILE = "LEAN435_BIN_SHARED_LIBRARIES_AND_LEAN_OBJECTS_V1"
CHUNK = 1024 * 1024
OBJECT_SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
REQUIRED_MEMBERS = {
    "bin/lean", "bin/lake", "bin/leanexport", "bin/leanchecker", "bin/nanoda_bin",
    "lib/lean/libInit_shared.so", "lib/lean/libleanshared.so",
    "lib/lean/libleanshared_1.so", "lib/lean/libleanshared_2.so",
    "lib/lean/libLake_shared.so", "lib/lean/Init.olean", "lib/lean/Lean.olean",
}


class AuthenticationError(RuntimeError):
    pass


def utc_now():
    return datetime.now(timezone.utc).isoformat()


def snapshot(s):
    return (s.st_dev, s.st_ino, s.st_mode, s.st_size, s.st_mtime_ns, s.st_ctime_ns)


def within(path, root):
    try:
        path.relative_to(root)
        return True
    except ValueError:
        return False


def category(rel):
    parts = PurePosixPath(rel).parts
    if not parts:
        return None
    if parts[0] == "bin":
        return "bin"
    name = parts[-1]
    if parts[0] == "lib" and (name.endswith(".so") or ".so." in name):
        return "shared_library"
    if parts[:2] == ("lib", "lean") and name.endswith(OBJECT_SUFFIXES):
        return "lean_object"
    return None


def archive_relative(name):
    """Accept only the expected archive root and paths without traversal."""
    while name.startswith("./"):
        name = name[2:]
    p = PurePosixPath(name)
    if p.is_absolute() or ".." in p.parts or not p.parts or p.parts[0] != ARCHIVE_ROOT:
        raise AuthenticationError(f"unexpected archive path: {name!r}")
    return "/".join(p.parts[1:])


def normalized_relative(name):
    if name.startswith("/"):
        raise AuthenticationError(f"absolute archive link target: {name!r}")
    result = posixpath.normpath(name)
    if result == ".." or result.startswith("../"):
        raise AuthenticationError(f"archive link escapes root: {name!r}")
    return "" if result == "." else result


def link_destination(rel, entry):
    if entry["kind"] == "hardlink":
        # Tar hard-link names are archive-relative, not relative to the link.
        return archive_relative(entry["linkname"])
    return normalized_relative(posixpath.join(posixpath.dirname(rel), entry["linkname"]))


def resolve_archive(rel, catalog):
    """Resolve archive links, including links in parent path components."""
    seen = set()
    for _ in range(256):
        if rel in seen:
            raise AuthenticationError(f"archive link cycle at {rel!r}")
        seen.add(rel)
        parts = PurePosixPath(rel).parts
        replaced = False
        for end in range(1, len(parts) + 1):
            prefix = "/".join(parts[:end])
            entry = catalog.get(prefix)
            if entry is None:
                # Tar need not carry explicit directory entries.
                if end == len(parts):
                    raise AuthenticationError(f"archive link target missing: {rel!r}")
                continue
            if entry["kind"] in ("symlink", "hardlink"):
                target = link_destination(prefix, entry)
                rel = normalized_relative(posixpath.join(target, *parts[end:]))
                replaced = True
                break
            if end < len(parts) and entry["kind"] != "directory":
                raise AuthenticationError(f"archive parent is not a directory: {prefix!r}")
        if replaced:
            continue
        final = catalog.get(rel)
        if final is None or final["kind"] != "regular":
            raise AuthenticationError(f"selected archive member does not resolve to a file: {rel!r}")
        return rel
    raise AuthenticationError("archive link resolution limit exceeded")


def hash_stream(stream):
    h = hashlib.sha256()
    count = 0
    while True:
        block = stream.read(CHUNK)
        if not block:
            break
        h.update(block)
        count += len(block)
    return h.hexdigest(), count


def tar_entry(info):
    kind = ("regular" if info.isreg() else "directory" if info.isdir()
            else "symlink" if info.issym() else "hardlink" if info.islnk() else "special")
    return {"kind": kind, "size": info.size, "linkname": info.linkname,
            "mode": info.mode, "mtime": info.mtime}


def scan_archive(archive, catalog, hashes, extra_targets=None):
    """One streaming pass; do not retain file contents or extract any member."""
    first_pass = extra_targets is None
    seen = set()
    archive.seek(0)
    last_progress = time.monotonic()
    with zstandard.ZstdDecompressor().stream_reader(
        archive, read_across_frames=True, closefd=False
    ) as reader:
        with tarfile.open(fileobj=reader, mode="r|", bufsize=CHUNK) as bundle:
            for info in bundle:
                rel = archive_relative(info.name)
                if rel in seen:
                    raise AuthenticationError(f"duplicate archive member: {rel!r}")
                seen.add(rel)
                entry = tar_entry(info)
                if first_pass:
                    catalog[rel] = entry
                elif catalog.get(rel) != entry:
                    raise AuthenticationError(f"archive metadata changed between passes: {rel!r}")
                selected = bool(category(rel)) and entry["kind"] != "directory"
                if selected and entry["kind"] == "special":
                    raise AuthenticationError(f"special selected archive member: {rel!r}")
                want_hash = selected if first_pass else rel in extra_targets
                if want_hash and info.isreg():
                    member = bundle.extractfile(info)  # Stream only; never writes a file.
                    if member is None:
                        raise AuthenticationError(f"cannot read archive member: {rel!r}")
                    with member:
                        digest, count = hash_stream(member)
                    if count != info.size:
                        raise AuthenticationError(f"short archive member: {rel!r}")
                    hashes[rel] = {"sha256": digest, "bytes": count}
                if time.monotonic() - last_progress >= 10:
                    print(json.dumps({"phase": "archive_members", "headers": len(seen),
                                      "hashed_files": len(hashes)}), file=sys.stderr, flush=True)
                    last_progress = time.monotonic()
        # Consume the frame trailer and any remaining frames, validating zstd.
        while reader.read(CHUNK):
            pass
    if not first_pass and seen != set(catalog):
        raise AuthenticationError("archive member inventory changed between passes")


def installed_inventory(root):
    """Inventory selected physical files without following directory symlinks."""
    selected = {}
    for top in ("bin", "lib"):
        start = root / top
        if start.is_symlink() or not start.is_dir():
            raise AuthenticationError(f"installed {top} is not a physical directory")
        pending = [start]
        while pending:
            directory = pending.pop()
            with os.scandir(directory) as entries:
                for entry in entries:
                    p = Path(entry.path)
                    rel = p.relative_to(root).as_posix()
                    s = entry.stat(follow_symlinks=False)
                    if stat.S_ISDIR(s.st_mode):
                        pending.append(p)
                        continue
                    if stat.S_ISLNK(s.st_mode) and entry.is_dir(follow_symlinks=True):
                        # Do not silently omit possible selected files behind an alias.
                        raise AuthenticationError(f"directory symlink in covered installed tree: {rel}")
                    if category(rel):
                        selected[rel] = snapshot(s)
    return selected


def compare_installed(root, rel, entry, target, expected):
    path = root / rel
    before = path.lstat()
    expected_link = entry["kind"] == "symlink"
    if expected_link:
        if not stat.S_ISLNK(before.st_mode):
            raise AuthenticationError("archive symlink is not installed as a symlink")
        if os.readlink(path) != entry["linkname"]:
            raise AuthenticationError("installed symlink target text differs")
    elif not stat.S_ISREG(before.st_mode):
        raise AuthenticationError("archive regular/hard-link file is not installed as a regular file")
    resolved = path.resolve(strict=True)
    if not within(resolved, root):
        raise AuthenticationError("installed file resolves outside the toolchain")
    if expected_link and resolved.relative_to(root).as_posix() != target:
        raise AuthenticationError("installed symlink resolves to a different archive path")
    flags = os.O_RDONLY | getattr(os, "O_CLOEXEC", 0) | getattr(os, "O_NOFOLLOW", 0)
    with os.fdopen(os.open(resolved, flags), "rb") as stream:
        opened = os.fstat(stream.fileno())
        if not stat.S_ISREG(opened.st_mode):
            raise AuthenticationError("installed target is not a regular file")
        digest, count = hash_stream(stream)
        if snapshot(opened) != snapshot(os.fstat(stream.fileno())):
            raise AuthenticationError("installed contents changed while being hashed")
    if snapshot(before) != snapshot(path.lstat()) or path.resolve(strict=True) != resolved:
        raise AuthenticationError("installed path changed while being hashed")
    if snapshot(opened) != snapshot(resolved.stat()):
        raise AuthenticationError("installed target changed after being hashed")
    result = {"installed_sha256": digest, "installed_bytes": count,
              "installed_kind": "symlink" if expected_link else "regular",
              "installed_resolved_path": resolved.relative_to(root).as_posix()}
    stable = {"path": path, "path_snapshot": snapshot(before), "resolved": resolved,
              "target_snapshot": snapshot(opened)}
    if digest != expected["sha256"] or count != expected["bytes"]:
        result["error"] = "installed bytes differ from authenticated archive"
    return result, stable


def write_json_atomic(path, data):
    temp = path.with_name(path.name + ".tmp")
    with temp.open("x", encoding="utf-8") as stream:
        json.dump(data, stream, indent=2, sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temp, path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=Path(
        "/tmp/s4q-qualification-recovery/lean-4.35.0-linux.tar.zst"))
    parser.add_argument("--installed-root", type=Path, default=Path(
        "/workspace/scratch/7c9eaea640b5/toolchains/lean-4.35.0-linux"))
    parser.add_argument("--out-dir", type=Path, required=True)
    args = parser.parse_args()
    if args.archive.is_symlink():
        parser.error("--archive must be the regular downloaded archive, not a symlink")
    archive_path = args.archive.resolve(strict=True)
    root = args.installed_root.resolve(strict=True)
    out = args.out_dir.resolve()
    if not root.is_dir() or within(out, root) or out == archive_path:
        parser.error("invalid installed root or output directory overlaps the installed toolchain/archive")
    out.mkdir(parents=True, exist_ok=True)
    manifest_path = out / "runtime-members.jsonl"
    partial_path = out / "runtime-members.jsonl.partial"
    receipt_path = out / "runtime-receipt.json"
    for p in (manifest_path, partial_path, receipt_path, receipt_path.with_name(receipt_path.name + ".tmp")):
        if p.exists() or p.is_symlink():
            parser.error(f"refusing to overwrite previous evidence: {p}")

    receipt = {
        "schema": "S4Q_PINNED_LEAN_RUNTIME_AUTHENTICATION_V1", "profile": PROFILE,
        "status": "FAIL", "started_utc": utc_now(), "archive": str(archive_path),
        "verifier_path": str(Path(__file__).resolve()),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "installed_root": str(root), "release_url": RELEASE_URL,
        "release_metadata_url": RELEASE_METADATA_URL, "release_asset_id": 634574462,
        "expected_archive_bytes": ARCHIVE_BYTES, "expected_archive_sha256": ARCHIVE_SHA256,
        "lean_commit": LEAN_COMMIT, "nanoda_repository": "https://github.com/ammkrn/nanoda_lib",
        "nanoda_commit": NANODA_COMMIT, "archive_verified": False,
        "selected_inventory_complete": False, "comparisons_complete": False,
        "runtime_stable_during_comparison": False, "error_count": 0, "errors": [],
        "limitations": [
            "Authenticates selected installed bytes/layout at this observation; does not execute or qualify a proof.",
            "Archive hard links are compared as regular-file bytes; inode sharing and exact permission bits are not authenticated.",
            "System libraries outside the toolchain, sandbox operation, and source files are not authenticated here.",
            "Static libraries, C sources and headers are outside this runtime comparison profile.",
        ],
    }
    manifest_digest = hashlib.sha256()
    manifest_records = 0
    code = 1

    def error(message):
        receipt["error_count"] += 1
        if len(receipt["errors"]) < 200:
            receipt["errors"].append(message)

    with partial_path.open("xb") as ledger:
        def record(row):
            nonlocal manifest_records
            data = (json.dumps(row, sort_keys=True) + "\n").encode("utf-8")
            ledger.write(data)
            manifest_digest.update(data)
            manifest_records += 1

        try:
            flags = os.O_RDONLY | getattr(os, "O_CLOEXEC", 0) | getattr(os, "O_NOFOLLOW", 0)
            with os.fdopen(os.open(archive_path, flags), "rb") as archive:
                initial = os.fstat(archive.fileno())
                if not stat.S_ISREG(initial.st_mode) or initial.st_size != ARCHIVE_BYTES:
                    raise AuthenticationError("archive is not a regular file of the pinned byte size")
                print(json.dumps({"phase": "archive_full_sha256", "bytes": initial.st_size}),
                      file=sys.stderr, flush=True)
                digest, count = hash_stream(archive)
                receipt.update(actual_archive_sha256=digest, actual_archive_bytes=count)
                if digest != ARCHIVE_SHA256 or count != ARCHIVE_BYTES:
                    raise AuthenticationError("full archive SHA-256 or byte count differs from official pin")
                if snapshot(initial) != snapshot(os.fstat(archive.fileno())):
                    raise AuthenticationError("archive changed during full-file authentication")
                receipt["archive_verified"] = True

                catalog, hashes = {}, {}
                scan_archive(archive, catalog, hashes)
                selected = {p: e for p, e in catalog.items()
                            if category(p) and e["kind"] != "directory"}
                missing_required = sorted(REQUIRED_MEMBERS - set(selected))
                if missing_required:
                    raise AuthenticationError(f"pinned archive lacks required runtime members: {missing_required}")
                targets = {p: resolve_archive(p, catalog) for p in selected}
                extra_targets = set(targets.values()) - set(hashes)
                if extra_targets:
                    scan_archive(archive, catalog, hashes, extra_targets)
                if not set(targets.values()) <= set(hashes):
                    raise AuthenticationError("unresolved content hashes for selected archive links")

                installed = installed_inventory(root)
                receipt.update(selected_archive_members=len(selected), selected_installed_members=len(installed),
                               selected_inventory_complete=True, archive_headers=len(catalog),
                               additional_link_targets_hashed=len(extra_targets))
                counts = {"bin": 0, "shared_library": 0, "lean_object": 0}
                compared_bytes = 0
                stable_files = []
                last_progress = time.monotonic()
                for rel in sorted(selected):
                    entry, target = selected[rel], targets[rel]
                    expected = hashes[target]
                    counts[category(rel)] += 1
                    row = {"path": rel, "category": category(rel), "archive_kind": entry["kind"],
                           "archive_content_path": target, "archive_sha256": expected["sha256"],
                           "archive_bytes": expected["bytes"], "status": "FAIL"}
                    if entry["kind"] in ("symlink", "hardlink"):
                        row["archive_link_target"] = entry["linkname"]
                        row["archive_link_target_sha256"] = hashlib.sha256(os.fsencode(entry["linkname"])).hexdigest()
                    try:
                        result, stable = compare_installed(root, rel, entry, target, expected)
                        row.update(result)
                        stable_files.append(stable)
                        compared_bytes += result["installed_bytes"]
                        if "error" not in result:
                            row["status"] = "PASS"
                        else:
                            error(f"{rel}: {result['error']}")
                    except (OSError, RuntimeError) as exc:
                        row["error"] = str(exc)
                        error(f"{rel}: {exc}")
                    record(row)
                    if time.monotonic() - last_progress >= 10:
                        print(json.dumps({"phase": "installed_comparison", "members": manifest_records,
                                          "bytes_hashed": compared_bytes, "errors": receipt["error_count"]}),
                              file=sys.stderr, flush=True)
                        last_progress = time.monotonic()
                for rel in sorted(set(installed) - set(selected)):
                    error(f"extra selected installed artifact: {rel}")
                    record({"path": rel, "category": category(rel), "status": "EXTRA_INSTALLED",
                            "installed_lstat": installed[rel]})

                # Catch additions, replacements, or late changes during the scan.
                if installed_inventory(root) != installed:
                    raise AuthenticationError("installed selected inventory/metadata changed during comparison")
                for item in stable_files:
                    if (snapshot(item["path"].lstat()) != item["path_snapshot"]
                            or item["path"].resolve(strict=True) != item["resolved"]
                            or snapshot(item["resolved"].stat()) != item["target_snapshot"]):
                        raise AuthenticationError(f"installed member changed after comparison: {item['path']}")
                if (snapshot(initial) != snapshot(os.fstat(archive.fileno()))
                        or snapshot(initial) != snapshot(archive_path.stat())):
                    raise AuthenticationError("archive changed or its pathname was replaced during comparison")
                receipt.update(comparisons_complete=True, runtime_stable_during_comparison=True,
                               selected_category_counts=counts, compared_content_bytes=compared_bytes)
                if receipt["error_count"] == 0:
                    receipt["status"] = "PASS"
                    code = 0
        except KeyboardInterrupt:
            error("authentication interrupted; no successful receipt")
            code = 130
        except Exception as exc:
            error(f"{type(exc).__name__}: {exc}")
        finally:
            ledger.flush()
            os.fsync(ledger.fileno())
    os.replace(partial_path, manifest_path)
    receipt.update(finished_utc=utc_now(), member_manifest=str(manifest_path),
                   member_manifest_sha256=manifest_digest.hexdigest(), member_manifest_records=manifest_records)
    write_json_atomic(receipt_path, receipt)
    print(json.dumps({"status": receipt["status"], "archive_verified": receipt["archive_verified"],
                      "member_records": manifest_records, "errors": receipt["error_count"],
                      "receipt": str(receipt_path), "manifest": str(manifest_path)}), flush=True)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
