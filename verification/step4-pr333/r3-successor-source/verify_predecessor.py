"""Reproduce the original and R2 gates on their exact pre-R3 checkout."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ANCHOR = "fcb5e2c969438028371679b9f441eeba872383f3"
PREDECESSOR = "3dc7023b9ba36c191204914470ff7b6e2a8484ba"
SCOPE = "research.RHRC.integration.documentation_combined.merge_all_scope"
HISTORICAL = (
    ("verification/step4-pr333/integration-20261209/check_integration.py", "historical-original.json"),
    ("verification/step4-pr333/r2-integration-20261210/check_composition.py", "historical-r2.json"),
)


def git(repo, *args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(repo), *args])


def run(repo, *args, optimized=False, stdout=None):
    env = {**os.environ, "PYTHONPATH": str(repo), "PYTHONDONTWRITEBYTECODE": "1"}
    env.pop("PYTHONOPTIMIZE", None)
    mode = ["-O"] if optimized else []
    subprocess.run([sys.executable, *mode, "-B", *args], cwd=repo, env=env, stdout=stdout, check=True)


def check_scope(repo, output, stem, *, optimized):
    for mode, name in (("--check", "source"), ("--check-classification", "classification")):
        with (output / f"{stem}-{name}.json").open("xb") as receipt:
            run(repo, "-m", SCOPE, mode, optimized=optimized, stdout=receipt)


def verify(repo, head, output):
    if not re.fullmatch(r"[0-9a-f]{40}", head) or git(repo, "rev-parse", "HEAD").decode().strip() != head:
        raise ValueError("The reviewed R3 source must be the exact checked-out HEAD")
    git(repo, "merge-base", "--is-ancestor", ANCHOR, head)
    if output == repo or repo in output.parents:
        raise ValueError("Historical source receipts must be outside the governed checkout")
    output.mkdir(parents=True, exist_ok=True)
    optimized_output = output / "optimized"
    optimized_output.mkdir()
    modes = ((False, output), (True, optimized_output))
    with tempfile.TemporaryDirectory(prefix="pr333-exact-historical-") as workdir:
        prior = Path(workdir) / "predecessor"
        git(repo, "worktree", "add", "--detach", "--", str(prior), PREDECESSOR)
        try:
            for optimized, destination in modes:
                for helper, name in HISTORICAL:
                    run(prior, helper, "--repo", ".", "--head", PREDECESSOR, "--out", str(destination / name),
                        optimized=optimized)
                check_scope(prior, destination, "historical", optimized=optimized)
        finally:
            git(repo, "worktree", "remove", "--", str(prior))
    for optimized, destination in modes:
        check_scope(repo, destination, "r3", optimized=optimized)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--head", required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    verify(args.repo.resolve(), args.head, args.out.resolve())


if __name__ == "__main__":
    main()
