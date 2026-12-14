"""Prevent new transitive consumers of the expensive aggregate binding modules."""

from pathlib import Path
import re

if __package__:
    from .lean_imports import import_modules, strip_lean_comments
else:
    from lean_imports import import_modules, strip_lean_comments


ROOT = Path(__file__).resolve().parents[3]
# Keep each existing consumer in the guard as well. This prevents a new leaf
# from depending on an aggregate indirectly through the declaration exporter.
CONSUMERS = {
    "Zeta23.CCM": set(),
    "Zeta23.RHRC.Step123OutputBindings": set(),
    "Zeta23.RHRC.RegisteredClaimBindings": {"Zeta23.RHRC.DeclarationDependencyExport"},
    "Zeta23.RHRC.DeclarationDependencyExport": {"Zeta23.RHRC.OpicaBindings"},
    "Zeta23.RHRC.OpicaBindings": set(),
}
IMPORT_PREFIX = re.compile(r"(?m)^[ \t]*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?")
TARGET = re.compile(
    r"import\s*(?:all\s*)?(?:/-|--|(?:" + "|".join(map(re.escape, CONSUMERS)) + r")(?=\s|--|/-|$))"
)


def violations(module: str, source: str) -> list[str]:
    if not TARGET.search(source):
        return []
    # Normalize visibility and all-import headers for the shared RHRC parser.
    normalized = IMPORT_PREFIX.sub("import ", strip_lean_comments(source))
    return [
        f"{module} imports {target}. Import the required component instead."
        for target in import_modules(normalized)
        if target in CONSUMERS and module not in CONSUMERS[target]
    ]


def main() -> int:
    files = [ROOT / "Zeta23.lean"]
    for folder in ("Zeta23", "Zeta23Arithmetic", "Zeta23WindowArithmetic", "comparator"):
        files.extend(sorted((ROOT / folder).rglob("*.lean")))
    errors = []
    for path in files:
        relative = path.relative_to(ROOT).as_posix().removeprefix("comparator/")
        module = relative.removesuffix(".lean").replace("/", ".")
        errors.extend(violations(module, path.read_text(encoding="utf-8")))
    if errors:
        print("\n".join(errors))
        return 1
    print(f"Lean aggregate imports checked across {len(files)} modules")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
