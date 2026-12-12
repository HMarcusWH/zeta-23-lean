"""Verify exact Post290 project objects before reusing a CI cache."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess


MANIFEST = "post290-project-cache.json"
CONFIG = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")


def sha256_file(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def inventory(root):
    if root.is_symlink() or not root.is_dir():
        raise ValueError(f"Invalid project build directory {root}")
    files = {}
    for folder, directories, names in os.walk(root, followlinks=False):
        parent = Path(folder)
        for directory in directories:
            if not stat.S_ISDIR((parent / directory).lstat().st_mode):
                raise ValueError(f"Unexpected cache directory type {parent / directory}")
        for name in names:
            path = parent / name
            mode = path.lstat().st_mode
            if not stat.S_ISREG(mode):
                raise ValueError(f"Unexpected cache entry type {path}")
            relative = path.relative_to(root).as_posix()
            if relative != MANIFEST:
                files[relative] = [stat.S_IMODE(mode), sha256_file(path)]
    if not any(path.endswith(".olean") for path in files):
        raise ValueError("No compiled Lean project objects")
    return files


def snapshot(root, source):
    def git(*args):
        return subprocess.check_output(["git", "--no-replace-objects", *args], text=True).strip()

    if git("rev-parse", "--verify", "HEAD") != source:
        raise ValueError("Project cache source differs from the checked-out commit")
    return {
        "schema": "post290-project-cache-v2",
        "head": source,
        "tree": git("rev-parse", "HEAD^{tree}"),
        "config": {path: sha256_file(Path(path)) for path in CONFIG},
        "files": inventory(root),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("seal", "verify"))
    parser.add_argument("root", type=Path)
    parser.add_argument("source")
    args = parser.parse_args()
    path = args.root / MANIFEST
    expected = snapshot(args.root, args.source)
    if args.command == "seal":
        with path.open("x", encoding="utf-8") as stream:
            json.dump(expected, stream, sort_keys=True)
            stream.write("\n")
    elif json.loads(path.read_text(encoding="utf-8")) != expected:
        raise ValueError("Project cache manifest differs from the restored objects")
    print(f"Project cache {args.command} PASS for {len(expected['files'])} files")


if __name__ == "__main__":
    main()
