#!/usr/bin/env python3
"""Generate SOURCE ONLY for six proposed, unregistered R3 S4 follow-up roots.

Reuse the unchanged R2 consumer/control factories. Do not invoke its complete
generator or qualifier and do not change its registry/schema/count guards.
Every mathematical qualification phase stays NOT_RUN.
"""

import argparse
from collections import Counter
import datetime
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True

PROPOSAL = "verification/step4-pr333/r3-s4-followup-20261210/PROPOSED_SUPPLEMENTAL_ROOTS.json"
README = "verification/step4-pr333/r3-s4-followup-20261210/README.md"
GENERATOR = "verification/step4-pr333/r2-integration-20261210/generate_probes.py"
SCHEMA = "STEP4_R3_S4_FOLLOWUP_PROPOSED_SUPPLEMENTAL_MAP_V1"
SCOPES = ("marked-source-cost", "source-price-budget", "whole-source-index")
COUNTS = {scope: 2 for scope in SCOPES}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def identity(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--proposal", type=Path)
    args = parser.parse_args(argv)
    repo, out = args.repo.resolve(), args.out.resolve()
    proposal_path = args.proposal.resolve() if args.proposal else repo / PROPOSAL
    require(not out.exists(), "output must be a new directory")
    require(out != repo and repo not in out.parents, "output must be outside repository")
    proposed_bytes = proposal_path.read_bytes()
    record = json.loads(proposed_bytes)
    require(record["schema"] == SCHEMA, "proposal schema")
    require(record["status"] == "PROPOSED_FOR_CENTRAL_REVIEW_NOT_FROZEN_REGISTRY", "proposal status")
    require(record["proof_acceptance"] is False and record["original_contract_discharge"] == [],
            "proposal admission changed")
    require(record["phase_status"] == {phase: "NOT_RUN" for phase in record["required_phases"]},
            "proposal qualification status changed")
    rows = record["roots"]
    require(Counter(row["scope"] for row in rows) == COUNTS, "six-root three-scope population")
    require(len({row["id"] for row in rows}) == len({row["root"] for row in rows}) == 6,
            "duplicate or missing proposed roots")
    require(len(record["fixtures"]) == 3, "fixture population")
    require((record["original_contract_units"], record["original_expected_files"],
             record["original_registries"]) == (186, 136, 5), "original denominator changed")

    protected = {PROPOSAL: proposed_bytes, README: (repo / README).read_bytes()}
    helpers = {}
    for item in record["source_helpers"] + [record["original_r2_registry"]]:
        path = item["path"]
        target = (repo / path).resolve()
        require(repo in target.parents, "helper path escapes repository")
        data = target.read_bytes()
        observed = identity(data)
        require(observed["sha256"] == item["sha256"] and observed["git_blob"] == item["blob"],
                "helper/source-registry bytes changed: " + path)
        protected[path] = data
        helpers[path] = observed

    spec = importlib.util.spec_from_file_location("r3_followup_existing_generator", repo / GENERATOR)
    require(spec is not None and spec.loader is not None, "generator loader unavailable")
    existing = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(existing)
    try:
        existing.validate_registry(record, repo, check_files=False)
    except ValueError as exc:
        refusal = {"status": "REJECTED_AS_EXPECTED", "exception": "ValueError", "message": str(exc)}
    else:
        raise ValueError("unexpected R2 registry acceptance; stop source-only extraction")
    require(refusal["message"] == "registry schema", "unexpected original validator behavior")
    require(all(scope not in existing.SCOPE_COUNTS for scope in SCOPES),
            "proposed scope unexpectedly registered")
    helper = existing.load_comparator(repo)

    candidates = {}
    fixture_map = {item["path"]: item for item in record["fixtures"]}
    require(len(fixture_map) == 3, "duplicate fixture path")
    for row in rows:
        require(all(existing.NAME.fullmatch(row[field]) for field in
                    ("root", "expected", "module", "fixture_module")), "invalid Lean name")
        require(row["source"] == row["module"].replace(".", "/") + ".lean", "candidate module path")
        require(row["fixture_module"] == fixture_map[row["fixture"]]["module"], "fixture alias mismatch")
        require(row["status"] == "CANDIDATE_UNCOMPILED" and row["proof_acceptance"] is False
                and row["original_unit_discharge"] == [], "root status changed")
        data = existing.validate_binding(repo, row["source"], row["source_sha256"], row["source_blob"])
        protected[row["source"]] = data
        candidates[row["source"]] = {
            **identity(data), "module": row["module"], "qualification_status": "NOT_RUN",
            "direct_source_imports": existing.source_imports(data.decode()),
        }

    fixtures = {}
    new_modules = {row["module"] for row in rows}
    for item in record["fixtures"]:
        data = existing.validate_binding(repo, item["path"], item["sha256"], item["blob"])
        frozen = git(repo, "show", item["local_pre_candidate_commit"] + ":" + item["path"])
        require(data == frozen, "fixture differs from recorded pre-candidate freeze")
        imports = existing.source_imports(data.decode())
        require(not new_modules.intersection(imports), "fixture directly imports a new candidate")
        for row in rows:
            if row["fixture"] == item["path"]:
                name = row["expected"].rsplit(".", 1)[1]
                match = re.search(r"(?ms)^def " + re.escape(name) + r" : Prop :=\n.*?(?=\n\n|^end )",
                                  data.decode())
                require(match is not None and match.group(0) == row["literal_expected_definition"],
                        "literal expected definition mismatch: " + row["expected"])
        protected[item["path"]] = data
        fixtures[item["path"]] = {
            **identity(data), "module": item["module"], "direct_source_imports": imports,
            "freeze_commit": item["local_pre_candidate_commit"],
            "bytes_identical_to_freeze": True, "qualification_status": "NOT_RUN",
        }

    support = {}
    for item in record["support_sources"]:
        data = existing.validate_binding(repo, item["path"], item["sha256"], item["blob"])
        protected[item["path"]] = data
        support[item["path"]] = {
            **identity(data), "module": item["module"], "role": item["role"],
            "status": item["status"], "direct_source_imports": existing.source_imports(data.decode()),
        }

    out.mkdir(parents=True)
    files = {}

    def write(relative, data, **metadata):
        target = out / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as stream:
            stream.write(data)
        files[relative] = {**identity(data), **metadata}

    write("inputs/PROPOSED_SUPPLEMENTAL_ROOTS.json", proposed_bytes,
          role="exact_proposal_snapshot_not_registered")
    write("README.md", protected[README], role="review_and_source_only_instructions")
    write("generate_proposed_consumers.py", Path(__file__).read_bytes(),
          role="source_only_reproducer_not_qualifier")
    fixture_modules = []
    for item in record["fixtures"]:
        module = item["module"]
        write("source/" + module.replace(".", "/") + ".lean", protected[item["path"]],
              role="independent_expected_source_exact_copy", module=module,
              original_path=item["path"], qualification_status="NOT_RUN")
        fixture_modules.append(module)
    consumers = []
    for scope in SCOPES:
        members = [row for row in rows if row["scope"] == scope]
        module = "R3FollowupProbe.Check" + existing.module_stem(scope)
        text = existing.consumer(members, helper)
        require(sum(line.startswith("example : ") for line in text.splitlines()) == 2,
                "consumer receiving-term population")
        require(sum(line.startswith("#print axioms ") for line in text.splitlines()) == 2,
                "consumer axiom-request population")
        write("source/" + module.replace(".", "/") + ".lean", text.encode(),
              role="proposed_exact_type_binder_axiom_consumer", module=module,
              scope=scope, scope_registration="PROPOSED_UNREGISTERED",
              roots=[row["root"] for row in members], expected_exit=0,
              exact_type_marker=helper.TYPE_MARKER, binder_marker=helper.BINDER_MARKER,
              generation="unchanged_existing.consumer", qualification_status="NOT_RUN")
        consumers.append(module)
    controls = []
    control_records = []
    for suffix, (text, diagnostic) in existing.control_sources(helper).items():
        module = "R2Probe.Control" + suffix
        write("source/" + module.replace(".", "/") + ".lean", text.encode(),
              role="unchanged_established_comparator_control", module=module,
              expected_exit=0 if diagnostic is None else 1,
              required_rejection_marker=diagnostic,
              generation="unchanged_existing.control_sources", qualification_status="NOT_RUN")
        controls.append(module)
        control_records.append({"module": module, "expected_exit": 0 if diagnostic is None else 1,
                                "required_rejection_marker": diagnostic, "status": "NOT_RUN"})
    require(len(controls) == 5, "established control population changed")
    require(sum(path.endswith(".lean") for path in files) == 11, "generated Lean source population")

    unchanged = {path: (repo / path).read_bytes() == data for path, data in protected.items()}
    require(all(unchanged.values()), "input bytes changed during extraction")
    candidate_modules = [
        "Zeta23Arithmetic.Research.Step4Compression.S4.MarkedSourceCost",
        "Zeta23Arithmetic.Research.Step4Compression.S4.WholeSourceIndex",
    ]
    require(new_modules == set(candidate_modules), "candidate module population changed")
    receipt = {
        "schema": "STEP4_R3_S4_FOLLOWUP_COMPARISON_SOURCE_RECEIPT_V1",
        "generation_status": "SOURCE_GENERATED_NOT_ELABORATED",
        "scope_eligibility": "PROPOSED_UNREGISTERED_NOT_ACCEPTED_BY_EXISTING_R2_DRIVER",
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "repository": str(repo), "repository_head": git(repo, "rev-parse", "HEAD").decode().strip(),
        "repository_tree": git(repo, "rev-parse", "HEAD^{tree}").decode().strip(),
        "head_note": "The head locates the checkout; working candidate bytes are separately bound. No qualification is implied.",
        "proposal": {"path": str(proposal_path), **identity(proposed_bytes)},
        "helpers_and_original_registry": helpers,
        "existing_registry_validation": refusal,
        "existing_generator_generate_invoked": False, "existing_qualifier_invoked": False,
        "scope_table_contains_proposed_scopes": {scope: False for scope in SCOPES},
        "protected_input_bytes_unchanged": unchanged,
        "source_binding_status": "MATCHES_PROPOSED_MAP_HASHES_NOT_REGISTRY_ACCEPTANCE",
        "candidates": candidates, "fixtures": fixtures, "support_sources": support,
        "scopes": record["scopes"], "root_count": 6,
        "roots": [{key: row[key] for key in ("id", "root", "module", "source", "source_sha256",
                   "source_blob", "expected", "fixture", "fixture_module", "scope", "status")}
                  for row in rows],
        "intended_order_not_executed": {
            "0_authenticated_actual_stage_and_fixture_prerequisites": {
                "preexisting_candidate_support": [item["module"] for item in support.values()],
                "fixture_direct_imports": {item["module"]: item["direct_source_imports"]
                                           for item in fixtures.values()},
                "note": "UniversalSourceDepth needs its own independent fixture and fresh candidate treatment; no inherited object or status is promoted.",
            },
            "1_independent_expected_modules": fixture_modules,
            "2_fresh_candidate_modules": candidate_modules,
            "3_positive_then_negative_comparator_controls": controls,
            "4_exact_type_binder_axiom_consumers": consumers,
            "5_remaining_qualification": ["four_channel_closure", "fresh_stock_kernel", "fresh_repeat",
                                          "independent_dependencies", "alternate", "intended_controls"],
        },
        "prerequisite_inventory_status": "DIRECT_IMPORT_HEADERS_ONLY_NOT_FULL_BUILD_PLAN_OR_CLOSURE",
        "controls": control_records, "compiler": record["compiler"],
        "allowed_axioms": record["allowed_axioms"], "forbidden_proof_inputs": record["forbidden_proof_inputs"],
        "retained_specialist_inputs": record["retained_specialist_inputs"],
        "specialist_input_status": "RETAINED_B051_B052_AND_ARITHMETIC_OBLIGATIONS_OPEN",
        "phase_status": {phase: "NOT_RUN" for phase in record["required_phases"]},
        "compiled_modules": [], "lean_processes_started": 0,
        "original_contract_units": 186, "original_expected_files": 136, "original_registries": 5,
        "original_contract_discharge": [], "stock_checks": 0,
        "proof_acceptance": False, "independent_supplier_admitted": False,
        "full_qualification": False, "claim_status": record["claim_status"], "files": files,
    }
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    members = sorted(path for path in out.rglob("*") if path.is_file())
    (out / "SHA256SUMS").write_text("".join(identity(path.read_bytes())["sha256"] + "  " +
                                   str(path.relative_to(out)) + "\n" for path in members))
    print(json.dumps({"out": str(out), "root_count": 6, "fixture_count": 3, "consumer_count": 3,
                      "control_count": 5, "lean_source_count": 11,
                      "existing_registry_validation": refusal,
                      "status": receipt["generation_status"],
                      "receipt_sha256": identity((out / "receipt.json").read_bytes())["sha256"]}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
