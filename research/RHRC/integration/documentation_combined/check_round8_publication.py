"""Verify the December publication and the Round 8 reader errata without editing either archive."""

import argparse
from collections import Counter
import html
from pathlib import PurePosixPath
import posixpath
import re
import subprocess
from urllib.parse import unquote, urlsplit

from . import check_publication as publication
from .check_publication import ROOT, git, require

SEALED = "c69804f399839dec6ea972bca4a7b0cab49d9092"
ERRATA = "docs/round8-reader-errata.md"
STEP4 = "research/step4-local-20261212/"
SPEC = "research/round8-native-20261214/specification/"
COPIES = {
    SPEC + "proofs/02-Theta-Bridge.md": STEP4 + "transfer/Bridge.md",
    SPEC + "sources/Shell.md": STEP4 + "local/proofs/Shell.md",
    SPEC + "sources/Theta.md": STEP4 + "local/proofs/Theta.md",
}

# The nine formulae contain Markdown-like coefficient, ring or operator notation.
# Only complete matches within paired TeX delimiters on these frozen lines qualify.
TEX_LINES = {
    STEP4 + "advances/proofs/Prime.md": {170},
    STEP4 + "advances/study/continuation/I19.md": {122},
    STEP4 + "advances/study/continuation/Local.md": {192},
    STEP4 + "advances/study/continuation/Native.md": {98, 117},
    STEP4 + "blocks/cutoff.md": {181},
    STEP4 + "dual/source/Source.md": {46},
    STEP4 + "origin/replace.md": {166},
    STEP4 + "research/m48/TwistedLetters.md": {210},
}
TEX = re.compile(r"(?ms:^[ \t]*\$\$[ \t]*$.*?^[ \t]*\$\$[ \t]*$)|"
                 r"\\\([^\n]*?\\\)|(?<![\\$])\$(?!\$)[^$\n]+(?<!\\)\$(?!\$)")

PIN = "https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23Arithmetic/"
# Match the entire original URL in its source guide. Never truncate an arbitrary range.
PIN_EDITS = {
    (STEP4 + guide, PIN + module + ".lean#" + old): PIN + module + ".lean#" + new
    for guide, module, old, new in (
        ("advances/proofs/Peak.md", "New/Data/AdmissibleData", "L108-L162", "L108-L159"),
        ("local/proofs/OnePrime.md", "New/Exchange/TriangleLevelExponent", "L171-L185", "L171-L181"),
        ("local/proofs/OnePrime.md", "Research/Step4Compression/S3/ComparisonFormsOfRowPos", "L18-L68", "L18-L58"),
        ("local/proofs/Ribet.md", "New/Selmer/RibetElement", "L130-L233", "L130-L231"),
        ("research/m48/Seesaw.md", "New/Seesaw/EqualLinesOrbit", "L89-L119", "L89-L114"),
        ("research/m48/Seesaw.md", "New/Seesaw/GradingsOfY", "L201-L231", "L201-L230"),
        ("research/m48/Seesaw.md", "New/Seesaw/MovedVacuumComb", "L16-L43", "L17-L30"),
        ("research/m48/Seesaw.md", "New/Seesaw/AdmissibleEvaluation", "L168-L234", "L170-L223"),
        ("advances/study/continuation/GWIN.md", "Research/Step4Compression/Continuation/PrimeErrorDirichletSeries",
         "L47-L72", "L47-L64"),
        ("advances/study/continuation/GWIN.md", "Research/Step4Compression/S34Slack/Targets", "L8-L21", "L8-L17"),
    )
}
REVIEWED = COPIES.keys() | TEX_LINES.keys() | {path for path, _ in PIN_EDITS}


def read_guide(path):
    data = (ROOT / path).read_bytes()
    if path in REVIEWED:
        require(data == git("show", f"{SEALED}:{path}"), f"Reviewed source changed: {path}")
    if path in COPIES:
        require(data == (ROOT / COPIES[path]).read_bytes(), f"Relocated copy differs: {path}")
    return publication.without_fences(data.decode())


def links(path, body):
    """Keep normal Markdown, reference and HTML links even in guides containing TeX."""
    spans = [m.span() for m in TEX.finditer(body)] if path in TEX_LINES else []
    remaining = set(TEX_LINES.get(path, ()))
    for match in publication.LINK.finditer(body):
        if match[1] and any(lo <= match.start() and match.end() <= hi for lo, hi in spans):
            line = body.count("\n", 0, match.start()) + 1
            if line in remaining:
                remaining.remove(line)
                continue
        yield html.unescape(next(v for v in match.groups() if v).strip("<>"))
    require(not remaining, f"Missing reviewed TeX in {path} at {sorted(remaining)}")


def check_pins(pinned, fetch_pins):
    for revision in sorted({r for _, r, _, _ in pinned}):
        if subprocess.run(["git", "-C", str(ROOT), "cat-file", "-e", revision + "^{commit}"],
                          stderr=subprocess.DEVNULL).returncode:
            require(fetch_pins, f"Missing immutable Git commit {revision}. Run with --fetch-pins.")
            git("fetch", "--no-tags", "--no-write-fetch-head", "origin", revision)
            git("cat-file", "-e", revision + "^{commit}")
    for kind, revision, path, fragment in sorted(pinned):
        if path:
            actual = git("cat-file", "-t", f"{revision}:{path}").decode().strip()
            require(actual == ("tree" if kind == "tree" else "blob"), f"Wrong Git object type: {path}")
            publication.check_fragment(revision, path, fragment)


def check_errata(relocated, corrected, published):
    require(relocated.total() == 13, "Unexpected number of relocated links")
    require(corrected == Counter(PIN_EDITS.values()), "Missing or duplicated historical pin")
    originals = Counter(posixpath.relpath(p, posixpath.dirname(ERRATA)) for p in COPIES.values())
    missing = (relocated + corrected + originals) - published
    require(not missing, f"{ERRATA}: missing reader corrections {list(missing)}")


def reader_links(fetch_pins):
    # Preserve the December checker's guide selection, including all changed Markdown.
    files = set(git("ls-files", "-z").decode().rstrip("\0").split("\0"))
    changed = set(git("diff", "--name-only", "--diff-filter=ACMR", "-z", publication.SOURCE).decode().split("\0"))
    guides = sorted(p for p in files if p.endswith(".md") and (
        p in changed or p.startswith(("docs/", publication.RELEASE + "/")) or p in {"README.md", "papers/README.md"}
        or re.fullmatch(r"verification/(?:[^/]+/)?README\.md", p)))
    require(REVIEWED | set(COPIES.values()) | {ERRATA} <= set(guides), "Round 8 reader inventory incomplete")
    directories = {str(parent) for p in files for parent in PurePosixPath(p).parents}
    pinned, local = set(), 0
    relocated, corrected, published = Counter(), Counter(), Counter()
    for path in guides:
        origin = COPIES.get(path, path)
        for raw in links(path, read_guide(path)):
            url = PIN_EDITS.get((path, raw), raw)
            if raw != url:
                corrected[url] += 1
            if path == ERRATA:
                published[url] += 1
            target = urlsplit(url)
            fragment = unquote(target.fragment)
            if target.scheme or target.netloc:
                match = publication.GITHUB.fullmatch(target.path) if target.hostname == "github.com" else None
                if match:
                    pinned.add((*match.group(1, 2), unquote(match[3] or ""), fragment))
                continue
            rel = unquote(target.path)
            rel = posixpath.normpath(posixpath.join(posixpath.dirname(origin), rel)).lstrip("/") if rel else path
            require(rel in files or rel in directories, f"{path}: missing {rel}")
            publication.check_fragment("WORKTREE", rel, fragment)
            if origin != path:
                relocated[posixpath.relpath(rel, posixpath.dirname(ERRATA))] += 1
            local += 1
    check_errata(relocated, corrected, published)
    check_pins(pinned, fetch_pins)
    return len(guides), local, len(pinned)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch-pins", action="store_true", help="Fetch missing immutable commits from origin")
    args = parser.parse_args()
    publication.catalog()
    publication.master_volumes()
    guides, local, pinned = reader_links(args.fetch_pins)
    print(f"PASS: 52 latest manuscripts, 95 archived PDFs, four master volumes, 842 TeX locators; "
          f"{guides} reader documents, {local} relative links, {pinned} distinct pinned targets.")
    print(f"Verified {ERRATA}: 13 relocated links, 10 corrected ranges and 9 TeX expressions.")


if __name__ == "__main__":
    main()
