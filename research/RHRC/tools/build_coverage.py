"""Describe static Lean coverage for the checked-out build and verification entrypoints."""

import argparse
import json
from pathlib import Path
import subprocess
import tomllib

from .lean_imports import import_modules


CHECKED_ENTRYPOINTS = ("Zeta23", "Zeta23.CCM", "Zeta23.CCM.ClaimBindings")
COMPARATOR = ("ChallengeDeps", "Challenge", "Challenge.XiPrime", "Solution", "Solution.XiPrime",
              "PrintAxioms", "PrintAxioms.XiPrime", "PrintAxioms.PairCeiling")
SCOPES = {
    "native": ("verification/native-three-proof/", "native-three-proof-review.yml"),
    "window": ("verification/direct-arithmetic-window/", "direct-arithmetic-window-review.yml"),
    "displacement": ("verification/direct-displacement/", "direct-displacement-review.yml"),
    "compact_window": ("verification/compact-window/", "compact-window-review.yml"),
    "step4": ("verification/step4-pr333/", "step4-pr333-integrated-qualification.yml"),
}


def get_report(repo):
    def git(*args):
        return subprocess.check_output(["git", "--no-replace-objects", "-C", str(repo), *args])

    paths = sorted(path.decode() for path in git("ls-files", "-z", "--", "*.lean").split(b"\0") if path)
    modules = {}
    fixtures = []
    for path in paths:
        if path.startswith(("research/", "verification/")):
            fixtures.append(path)
            continue
        module = path.removeprefix("comparator/").removesuffix(".lean").replace("/", ".")
        if module in modules:
            raise ValueError(f"Duplicate module {module} in {path} and {modules[module]}")
        modules[module] = path
    imports = {module: sorted(set(import_modules((repo / path).read_text(encoding="utf-8"))) & modules.keys())
               for module, path in modules.items()}

    def closure(root):
        if root not in modules:
            raise ValueError(f"Unresolved build entrypoint {root}")
        pending = [root]
        seen = set()
        while pending:
            module = pending.pop()
            if module not in seen:
                seen.add(module)
                pending.extend(imports[module])
        return sorted(seen)

    config = tomllib.loads((repo / "lakefile.toml").read_text(encoding="utf-8"))
    root_entries = sorted(set(config["defaultTargets"]) | set(CHECKED_ENTRYPOINTS))
    entrypoints = {module: closure(module) for module in (*root_entries, *COMPARATOR)}
    reachable = set().union(*entrypoints.values())
    return {
        "schema": "RHRC_LEAN_BUILD_COVERAGE_V1",
        "head": git("rev-parse", "HEAD").decode().strip(),
        "tree": git("rev-parse", "HEAD^{tree}").decode().strip(),
        "lean_toolchain": (repo / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "lake_default_targets": config["defaultTargets"],
        "root_and_comparator_import_closures": entrypoints,
        "modules": modules,
        "outside_listed_import_closures": sorted(modules.keys() - reachable),
        "staged_workflow_fixtures": {
            name: {"workflow": workflow, "files": [p for p in fixtures if p.startswith(prefix)]}
            for name, (prefix, workflow) in SCOPES.items()
        },
        "other_verification_sources": [
            p for p in fixtures
            if p.startswith("verification/") and not any(p.startswith(prefix) for prefix, _ in SCOPES.values())
        ],
        "research_sources": [p for p in fixtures if p.startswith("research/")],
        "interpretation": "Static import and fixture inventory. Lake library globs, staged overlays, and "
                          "actual compiled or verified modules are recorded by their execution receipts.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[3])
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    report = get_report(args.repo.resolve())
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Lean build coverage wrote {len(report['modules'])} project and comparator module paths")


if __name__ == "__main__":
    main()
