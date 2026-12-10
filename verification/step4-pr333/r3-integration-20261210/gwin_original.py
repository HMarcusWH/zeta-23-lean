#!/usr/bin/env python3
"""Use the delivered exact successor provenance with the original analytic qualifier."""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
ANALYTIC = HERE.parent / "integration-20261209/analytic/qualify.py"
VALIDATOR = HERE.parent / "r3-gwin-followup-20261210/gamma-provenance/validate.py"
SCOPE = "gwin-original"


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def checked_provenance(central, validator):
    proof = validator.validate(REPO, REPO)
    ident = central.identity()
    central.require(proof["schema"] == "R3_GWIN_PROPOSED_AUTHENTICATED_SUCCESSOR_SCOPE_V1"
                    and proof["status"] == "PROPOSAL_SOURCE_VALIDATED"
                    and proof["scope_name"] == SCOPE
                    and all(proof["source"][field] == value for field, value in ident.items())
                    and proof["scope_snapshot"] == central.SCOPES["scopes"][SCOPE]
                    and proof["original_freezes_preserved"] is True
                    and proof["proof_acceptance"] is False
                    and proof["independent_supplier_admitted"] is False,
                    "delivered successor provenance does not bind the exact live scope")
    return proof


def run(args, central, validator):
    proof = checked_provenance(central, validator)
    adoption = {
        "schema": "PR333_GWIN_ORIGINAL_SUCCESSOR_BINDING_V1",
        "head": proof["source"]["head"], "tree": proof["source"]["tree"],
        "adoption_driver_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "provenance": proof,
        "proof_acceptance": False, "independent_supplier_admitted": False,
    }
    if args.phase == "authenticate":
        args.out.parent.mkdir(parents=True, exist_ok=True)
        central.save(args.out, adoption)
        return
    receipt = args.out / "gamma-original-successor-provenance.json"
    if args.phase != "stock":
        central.require(json.loads(receipt.read_bytes()) == adoption,
                        "Gamma stock provenance receipt differs from live authentication")
    original_scope = central.scope

    def adopted_scope(name):
        if name == SCOPE:
            return proof["scope_snapshot"]
        return original_scope(name)

    central.scope = adopted_scope
    try:
        if args.phase == "stock":
            central.require(args.source_receipt is not None, "stock requires the ordinary stage receipt")
            central.stock(args.stage, args.out, args.source_receipt, SCOPE)
            central.save(receipt, adoption)
        else:
            getattr(central, args.phase)(args.stage, args.out, SCOPE)
    finally:
        central.scope = original_scope


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("authenticate", "stock", "closure", "alternate"))
    parser.add_argument("--stage", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--source-receipt", type=Path)
    args = parser.parse_args(argv)
    for key in ("stage", "out", "source_receipt"):
        if getattr(args, key) is not None:
            setattr(args, key, getattr(args, key).resolve())
    if args.phase != "authenticate" and args.stage is None:
        parser.error("--stage is required for qualification")
    central = load("r3_gwin_original_analytic", ANALYTIC)
    validator = load("r3_gwin_delivered_provenance", VALIDATOR)
    run(args, central, validator)


if __name__ == "__main__":
    main()
