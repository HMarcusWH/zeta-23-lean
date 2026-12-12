"""Replay the numerical and algebraic controls from their own directories."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
GROUPS = {"advances": 23, "sources": 1, "research": 12, "linkup": 6, "local": 8, "transfer": 2, "blocks": 1, "origin": 1}
WINDOW = "advances/study/continuation/Window_checks.py"
WINDOW_CONSUMER = "advances/proofs/WeilWindow_checks.py"
BRACKETS_SHA256 = "85d7b6ecbd12e5ad0e0ac09ee5415dbab719a44d67d80d66b44f48ccd77c5d5c"
ARGUMENTS = {
    "linkup/comb/check_comb.py": ["comb_results.json"],
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def verify_inputs():
    manifest = ROOT / "SHA256SUMS"
    expected = manifest.read_text(encoding="utf-8").splitlines()
    actual = []
    for path in sorted(ROOT.rglob("*")):
        check(not path.is_symlink(), f"Unexpected link {path}")
        if path.is_file() and path != manifest:
            actual.append(sha256(path.read_bytes()).hexdigest() + "  " + path.relative_to(ROOT).as_posix())
    check(actual == expected, "Source or inventory differs from SHA256SUMS")
    print("Source hashes verified", len(expected), flush=True)


def run(groups):
    passed = 0
    with tempfile.TemporaryDirectory() as work:
        regenerated = Path(work) / "brackets.txt"
        for group in groups:
            files = sorted((ROOT / group).rglob("*.py"))
            check(len(files) == GROUPS[group], "Test inventory differs for " + group)
            files.sort(key=lambda f: f.relative_to(ROOT).as_posix() != WINDOW)
            for path in files:
                name = path.relative_to(ROOT).as_posix()
                args = ARGUMENTS.get(name, [])
                if name == WINDOW:
                    args = ["--brackets", str(regenerated)]
                elif name == WINDOW_CONSUMER:
                    args = [str(regenerated)]
                print("Running", name, flush=True)
                # Several historical controls use Python assert. Always run them
                # with assertions enabled, even if the driver was passed -O.
                subprocess.run([sys.executable, "-IB", path.name, *args], cwd=path.parent, check=True)
                if name == WINDOW:
                    check(sha256(regenerated.read_bytes()).hexdigest() == BRACKETS_SHA256,
                          "Reconstructed brackets differ")
                passed += 1
    print("Programs completed", passed, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", choices=list(GROUPS), action="append", help="Repeat to select groups")
    parser.add_argument("--inventory-only", action="store_true")
    options = parser.parse_args()
    verify_inputs()
    if not options.inventory_only:
        run(options.group or GROUPS)
