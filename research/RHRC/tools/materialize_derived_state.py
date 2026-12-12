from __future__ import annotations

import argparse
import subprocess
import sys
import shutil
import json
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parents[1]


def run(cmd: list[str]) -> None:
    print("+", " ".join(cmd), flush=True)
    start = time.monotonic()
    try:
        subprocess.run(cmd, cwd=REPO, check=True)
    finally:
        print(f"RHRC elapsed {Path(cmd[1]).name} {time.monotonic() - start:.2f}s", flush=True)


GENERATED_TARGETS = [
    ROOT / "graph" / "compiler",
    ROOT / "graph" / "generated",
    ROOT / "integration" / "generated",
    ROOT / "ffbbp" / "generated",
    ROOT / "ool" / "generated",
]


def _generated_products() -> set[Path]:
    paths = json.loads(subprocess.check_output(
        [sys.executable, "-B", str(ROOT / "graph" / "build.py"), "--list-products"],
        cwd=REPO,
    ))
    return {REPO / path for path in paths}


def _stage_target(target: Path, backup: Path, products: set[Path]) -> None:
    # Old bytes stay on the same volume until all downstream gates pass.
    # Only auxiliary files (history, indexes) need copying into the new tree.
    if target.is_symlink() or target.resolve() != target:
        raise RuntimeError(f"linked generated directory: {target}")
    if not target.exists():
        return
    if not target.is_dir():
        raise RuntimeError(f"expected generated directory: {target}")
    backup.parent.mkdir(parents=True, exist_ok=True)
    target.rename(backup)

    def ignore(directory, names):
        skip = []
        for name in names:
            source = Path(directory) / name
            if source.is_symlink():
                raise RuntimeError(f"linked generated path: {source}")
            if target / source.relative_to(backup) in products and source.is_file():
                skip.append(name)
        return skip

    shutil.copytree(backup, target, ignore=ignore)


def materialize() -> None:
    products = _generated_products()
    # A fixed transaction directory excludes concurrent writers and preserves
    # untouched originals for recovery if the process is killed mid-write.
    transaction = ROOT / ".rhrc-materialization"
    transaction.mkdir()
    entries = []
    try:
        for target in GENERATED_TARGETS:
            backup = transaction / target.relative_to(ROOT)
            entries.append((target, backup, target.exists()))
            _stage_target(target, backup, products)
        _materialize_impl()
    except BaseException:
        for target, backup, existed in reversed(entries):
            if existed and not backup.exists():
                continue  # Failure preceded this target's rename.
            if target.exists():
                shutil.rmtree(target)
            if existed:
                backup.rename(target)
        # If rollback itself fails, leave the remaining original trees intact.
        shutil.rmtree(transaction)
        raise
    shutil.rmtree(transaction)


def _materialize_impl() -> None:
    # Ordering is intentional:
    # 1. exact registered compiler dependencies feed RHKG;
    # 2. RHKG source census feeds source-candidate exactification;
    # 3. exactified source candidates feed FFBBP/source-only dependency export;
    # 4. source-only compiler products feed the contact-quotient view;
    # 5. those products plus RHKG frontiers feed the OoL phase atlas.
    run([sys.executable, str(ROOT / "tools" / "lean_dependency_extract.py"), "--write"])
    run([sys.executable, str(ROOT / "graph" / "build.py"), "--write"])
    run([sys.executable, str(ROOT / "integration" / "candidate_exactify.py"), "--write"])
    run([sys.executable, str(ROOT / "ffbbp" / "rhkg_assurance.py"), "--write"])
    run([
        sys.executable,
        str(ROOT / "integration" / "source_only_dependency_extract.py"),
        "--write",
    ])
    run([sys.executable, str(ROOT / "graph" / "contact_quotient_dependency_extract.py"), "--write"])
    run([sys.executable, str(ROOT / "graph" / "contact_quotient_view.py"), "--write"])
    run([sys.executable, str(ROOT / "ool" / "rhkg_phase_atlas.py"), "--write"])
    # Validate only after every declared generated product exists. The
    # contact-quotient products are generated downstream of source-only
    # exactification and therefore do not exist immediately after graph/build.
    run([sys.executable, str(ROOT / "graph" / "validate.py")])


def check() -> None:
    if (ROOT / ".rhrc-materialization").exists():
        raise RuntimeError("unresolved RHRC materialization transaction")
    run([sys.executable, str(ROOT / "graph" / "build.py"), "--check-inputs"])
    run([sys.executable, str(ROOT / "tools" / "lean_dependency_extract.py"), "--check"])
    run([sys.executable, str(ROOT / "graph" / "build.py"), "--check"])
    run([sys.executable, str(ROOT / "graph" / "validate.py")])
    run([sys.executable, str(ROOT / "integration" / "candidate_exactify.py"), "--check"])
    run([sys.executable, str(ROOT / "ffbbp" / "rhkg_assurance.py"), "--check"])
    run([
        sys.executable,
        str(ROOT / "integration" / "source_only_dependency_extract.py"),
        "--check",
    ])
    run([sys.executable, str(ROOT / "graph" / "contact_quotient_dependency_extract.py"), "--check"])
    run([sys.executable, str(ROOT / "graph" / "contact_quotient_view.py"), "--check"])
    run([sys.executable, str(ROOT / "ool" / "rhkg_phase_atlas.py"), "--check"])


def main() -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Materialize/check the complete deterministic RHKG-derived state in "
            "dependency order"
        )
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument(
        "--write",
        action="store_true",
        help="regenerate the complete derived-state stack in the working tree",
    )
    group.add_argument(
        "--check",
        action="store_true",
        help="verify the complete derived-state stack is byte-current",
    )
    args = parser.parse_args()

    if args.write:
        materialize()
        print("RHRC DERIVED STATE: MATERIALIZED")
    else:
        check()
        print("RHRC DERIVED STATE: PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
