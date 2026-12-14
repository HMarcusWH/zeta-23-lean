"""Run frozen compact preparation without sharing the candidate's Git metadata."""

import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


R23 = "994a89572452c01085e1528adc279c7cc4c514e1"
FREEZE = "ac1f14e833d7067f0b1ebb78a238163023cd94d4"
PREPARE = "verification/step4-pr333/prepare_successor.sh"


def git(repo, *args):
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", str(repo), *args])


def source_identity(repo):
    if git(repo, "rev-parse", "--is-shallow-repository").strip() != b"false":
        raise ValueError("Historical preparation requires the complete source history")
    return {
        "head": git(repo, "rev-parse", "HEAD").decode().strip(),
        "tree": git(repo, "rev-parse", "HEAD^{tree}").decode().strip(),
        "ancestry_sha256": hashlib.sha256(git(repo, "rev-list", "--parents", "HEAD")).hexdigest(),
        "shallow": False,
    }


@contextmanager
def isolated_checkout(repo, revision, scratch):
    repo = Path(repo).resolve()
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("The historical checkout must name an exact commit")
    before = source_identity(repo)
    tree = git(repo, "rev-parse", revision + "^{tree}").decode().strip()
    with tempfile.TemporaryDirectory(prefix="s3-history-", dir=scratch) as temporary:
        root = Path(temporary).resolve()
        checkout = root / "r23"
        # A local shared clone borrows immutable objects, but has its own refs,
        # shallow boundary and worktree registry.  Frozen scripts may fetch with
        # --depth without changing the source repository's ancestry.
        subprocess.run(["git", "clone", "--shared", "--no-checkout", "--",
                        str(repo), str(checkout)], check=True)
        git(checkout, "checkout", "--detach", revision)
        source_common = Path(git(repo, "rev-parse", "--path-format=absolute",
                                 "--git-common-dir").decode().strip()).resolve()
        private_common = Path(git(checkout, "rev-parse", "--path-format=absolute",
                                  "--git-common-dir").decode().strip()).resolve()
        if source_common == private_common or root not in private_common.parents:
            raise ValueError("Historical preparation must have private Git metadata")
        if (git(checkout, "rev-parse", "HEAD").decode().strip() != revision or
                git(checkout, "rev-parse", "HEAD^{tree}").decode().strip() != tree):
            raise ValueError("Historical checkout source identity differs")
        record = {
            "schema": "STEP4_HISTORICAL_CHECKOUT_ISOLATION_V1",
            "source": before,
            "historical": {"head": revision, "tree": tree},
            "private_git_metadata": True,
            "proof_acceptance": False,
        }
        try:
            yield checkout, root, record
        finally:
            if source_identity(repo) != before:
                raise ValueError("Historical preparation changed the source history")


def prepare(repo, stage, output, scratch):
    stage, output = Path(stage).resolve(), Path(output).resolve()
    with isolated_checkout(repo, R23, scratch) as (checkout, temporary, record):
        if temporary in stage.parents or temporary in output.parents:
            raise ValueError("Prepared source and evidence must outlive the private checkout")
        env = dict(os.environ, RUNNER_TEMP=str(temporary),
                   GIT_NO_REPLACE_OBJECTS="1", PYTHONDONTWRITEBYTECODE="1",
                   STEP4_REPLAY_SCOPE="continuation-intake-core",
                   STEP4_REPLAY_PURPOSE="stock", STEP4_SUCCESSOR_EXPECTED_FREEZE=FREEZE)
        subprocess.run(["bash", PREPARE, "compact", str(stage), str(output / "r23")],
                       cwd=checkout, env=env, check=True)
        record["historical_prepare_sha256"] = hashlib.sha256(
            (checkout / PREPARE).read_bytes()).hexdigest()
    with (output / "historical-checkout.json").open("x") as receipt:
        json.dump(record, receipt, indent=2)
        receipt.write("\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--stage", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--scratch", type=Path, default=None)
    args = parser.parse_args()
    prepare(args.repo, args.stage, args.out, args.scratch)


if __name__ == "__main__":
    main()
