"""Verify the December paper catalog, publication bytes and live reader links."""

import argparse
from collections import Counter
import csv
from functools import lru_cache
import hashlib
import html
import json
from io import TextIOWrapper
from pathlib import Path, PurePosixPath
import posixpath
import re
import subprocess
from urllib.parse import unquote, urlsplit
from zipfile import ZipFile

from ..documentation_2026_11_21.check_documentation import anchors, without_fences

ROOT = Path(__file__).resolve().parents[4]
SOURCE = "4af99494c5c7d40c04aefe7dc41e4f2b0c0a05af"
RELEASE = "papers/2026-12-04"
MASTER = f"{RELEASE}/master"
SERIES = ("I II III IV V VI VII VIII IX X XI XII XIII XIV XV XVI XVII XVIII XIX XX "
          "XXI XXII XXIII XXIV XXV XXVI XXVII XXVIII XXIX XXX XXXI XXXII XXXIII XXXIV XXXV").split()
# I–VI are identified by manuscript cross-references. The original filenames omit their numbers.
DECEMBER_CHAIN = [18, 20, 19, 22, 21, 23, *range(24, 41)]
LINK = re.compile(r"\[[^\]\n]*\]\(\s*(<[^>\n]+>|[^\s)]+)(?:\s+[\"'][^\n]*[\"'])?\)|"
                  r"^\s{0,3}\[[^\]\n]+\]:\s*(<[^>\n]+>|[^\s]+)|"
                  r"<(?:a|img)\b[^>]*?\b(?:href|src)=[\"']([^\"']+)[\"']", re.M | re.I)
GITHUB = re.compile(r"^/HMarcusWH/zeta-23-lean/(blob|tree|raw|commit)/([a-f0-9]{40})(?:/(.*))?$", re.I)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def manifest(path):
    return json.loads((ROOT / path).read_bytes())


def verify_bytes(path, row, data):
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    require(blob == row["git_blob_sha1"], f"{path}: Git blob differs from manifest")
    require(len(data) == row.get("size_bytes", row.get("bytes")), f"{path}: size differs")
    if "sha256" in row:
        require(hashlib.sha256(data).hexdigest() == row["sha256"], f"{path}: SHA-256 differs")


def catalog():
    old = manifest("papers/MANIFEST_2026-11-21.json")["files"]
    middle = manifest("papers/2026-11-26/MANIFEST.json")
    late = manifest("papers/2026-11-29/MANIFEST.json")["files"]
    december = manifest(f"{RELEASE}/MANIFEST.json")["files"]
    archives = [old, middle["files"], late, december]
    require([len(rows) for rows in archives] == [43, 6, 6, 40], "Unexpected archive size")
    files = {row["path"]: row for rows in archives for row in rows}
    require(len(files) == 95, "Duplicate archived PDF path")
    for path, row in files.items():
        verify_bytes(path, row, (ROOT / path).read_bytes())
    require((ROOT / middle["new_manuscript"]["path"]).is_file(), "Missing November Markdown predecessor")
    originals = {row["path"]: row for row in old}
    copies = set()
    for row in december:
        original = originals[row["original_path"]]
        require(original["git_blob_sha1"] == row["original_git_blob_sha1"], "Original Git blob differs")
        require(hashlib.sha256((ROOT / original["path"]).read_bytes()).hexdigest() == row["original_sha256"],
                f"{row['path']}: original SHA-256 differs")
        if row["git_blob_sha1"] == original["git_blob_sha1"]:
            copies.add(row["attachment"])
    require(copies == {28, 31, 32, 33}, "Unexpected identical reissues")
    by_attachment = {row["attachment"]: row["path"] for row in december}
    expected = [(None, by_attachment[i]) for i in range(1, 18)]
    numbered = {n: by_attachment[i] for n, i in zip(SERIES, DECEMBER_CHAIN)}
    for row in old:
        match = re.search(r"/Paper_(XXV|XXVI|XXVII)_", row["path"])
        if match:
            numbered[match[1]] = row["path"]
    for row in middle["files"] + late:
        numbered[row["paper"]] = row["path"]
    expected.extend((n, numbered[n]) for n in SERIES)
    require(len({r["git_blob_sha1"] for r in files.values()}) == 91, "Unexpected number of distinct PDFs")
    require(sum(r["release_pages"] for r in december) == 854, "December page count differs")
    require(sum(r["correction_sheet_pages"] for r in december) == 30, "Correction-sheet count differs")
    readme = (ROOT / "papers/README.md").read_text()
    section = readme.split("\n## Latest editions\n", 1)[1].split("\n## ", 1)[0]
    rows = []
    for line in section.splitlines():
        if line.startswith("|"):
            for match in re.finditer(r"\]\(([^)]+\.pdf)\)", line):
                first = line.split("|")[1].strip()
                rows.append((first if first in SERIES else None, "papers/" + match[1]))
    require(rows == expected, "Latest-edition table order, Roman ID or PDF differs from the manifests")


def master_volumes():
    manifest_data = manifest(f"{MASTER}/MANIFEST.json")
    require([row["pages"] for row in manifest_data["files"]] == [58, 642, 7, 5], "Volume list differs")
    for row in manifest_data["files"]:
        name = row["name"]
        if name == "Canonical_Weil_Companion.pdf":
            parts = sorted((ROOT / MASTER / "companion-download").glob("part-*.bin"))
            require([p.name for p in parts] == [f"part-{i:02}.bin" for i in range(7)], "Companion parts differ")
            data = b"".join(part.read_bytes() for part in parts)
        else:
            data = (ROOT / MASTER / name).read_bytes()
        verify_bytes(name, row, data)
    with ZipFile(ROOT / MASTER / "Canonical_Weil_Editable_Source.zip") as archive:
        require(archive.testzip() is None, "Editable source ZIP is corrupt")
        for name in ("reproduce_publication.py", "build_publication.py", "SHA256SUMS"):
            archive.getinfo(name)
        csv_name = "Canonical_Weil_Statement_Map_2026-12-04.csv"
        with (ROOT / MASTER / csv_name).open(newline="") as source:
            rows = list(csv.DictReader(source))
        with archive.open(csv_name) as packed, TextIOWrapper(packed, encoding="utf-8-sig", newline="") as source:
            require(list(csv.DictReader(source)) == rows, "Packaged statement map entries differ")
        require(Counter(row["volume"] for row in rows) == {"Journal": 68, "Companion": 774}, "Statement counts differ")
        require(len({(r["volume"], r["number"]) for r in rows}) == len(rows), "Duplicate statement ID")
        lengths = {}
        for row in rows:
            filename, number = row["tex_source"].rsplit(":", 1)
            if filename not in lengths:
                lengths[filename] = len(archive.read(filename).splitlines())
            require(1 <= int(number) <= lengths[filename], f"Invalid TeX locator: {row['tex_source']}")


@lru_cache(maxsize=16)
def source_text(revision, path):
    if revision == "WORKTREE":
        return (ROOT / path).read_text()
    return git("show", f"{revision}:{path}").decode()


def check_fragment(revision, path, fragment):
    lines = re.fullmatch(r"L(\d+)(?:-L(\d+))?", fragment)
    if lines:
        first, last = int(lines[1]), int(lines[2] or lines[1])
        require(1 <= first <= last <= len(source_text(revision, path).splitlines()),
                f"{revision}:{path}#{fragment} exceeds source range")
    elif fragment and path.lower().endswith(".md"):
        require(fragment in anchors(source_text(revision, path)), f"Unknown heading {path}#{fragment}")


def reader_links(fetch_pins):
    files = set(git("ls-files", "-z").decode().rstrip("\0").split("\0"))
    changed = set(git("diff", "--name-only", "--diff-filter=ACMR", SOURCE).decode().splitlines())
    guides = sorted(p for p in files if p.endswith(".md") and (
        p in changed or p.startswith(("docs/", RELEASE + "/")) or p in {"README.md", "papers/README.md"}
        or re.fullmatch(r"verification/(?:[^/]+/)?README\.md", p)))
    directories = {str(parent) for p in files for parent in PurePosixPath(p).parents}
    pinned = set()
    local = 0
    for path in guides:
        for links in LINK.findall(without_fences((ROOT / path).read_text())):
            target = urlsplit(html.unescape(next(v for v in links if v).strip("<>")))
            fragment = unquote(target.fragment)
            if target.scheme or target.netloc:
                match = GITHUB.fullmatch(target.path) if target.hostname == "github.com" else None
                if match:
                    pinned.add((*match.group(1, 2), unquote(match[3] or ""), fragment))
                continue
            rel = unquote(target.path)
            rel = posixpath.normpath(posixpath.join(posixpath.dirname(path), rel)).lstrip("/") if rel else path
            require(rel in files or rel in directories, f"{path}: missing {rel}")
            check_fragment("WORKTREE", rel, fragment)
            local += 1
    for revision in sorted({r for _, r, _, _ in pinned}):
        if subprocess.run(["git", "-C", str(ROOT), "cat-file", "-e", revision + "^{commit}"],
                          stderr=subprocess.DEVNULL).returncode:
            require(fetch_pins, f"Missing immutable Git commit {revision}. Run with --fetch-pins.")
            git("fetch", "--no-tags", "--no-write-fetch-head", "origin", revision)
    for kind, revision, path, fragment in sorted(pinned):
        if path:
            actual = git("cat-file", "-t", f"{revision}:{path}").decode().strip()
            require(actual == ("tree" if kind == "tree" else "blob"), f"Wrong Git object type: {path}")
            check_fragment(revision, path, fragment)
    return len(guides), local, len(pinned)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch-pins", action="store_true", help="Fetch missing immutable commits from origin")
    args = parser.parse_args()
    catalog()
    master_volumes()
    guides, local, pinned = reader_links(args.fetch_pins)
    print(f"PASS: 52 latest manuscripts, 95 archived PDFs, four master volumes, 842 TeX locators; "
          f"{guides} reader documents, {local} relative links, {pinned} distinct pinned targets.")


if __name__ == "__main__":
    main()
