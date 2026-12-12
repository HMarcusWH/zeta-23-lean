"""Bind the alternate-kernel receipts to the normal sealed Step 4 checkout."""

import argparse
import json
import os
from pathlib import Path

from canonical_successor import identity, require, write


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("prepare", "alternate"))
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    binding = identity(Path.cwd(), os.environ["STEP4_SOURCE_SHA"])
    binding["job"] = os.environ["GITHUB_JOB"]
    record = args.receipt / "source-identity.json"
    if args.mode == "prepare":
        args.receipt.mkdir(parents=True, exist_ok=True)
        require(not record.exists(), "alternate source receipt already exists")
        write(record, binding)
    else:
        require(json.loads(record.read_bytes()) == binding,
                "alternate consumer does not match the sealed source and job")


if __name__ == "__main__":
    main()
