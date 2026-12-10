"""Check the reviewed input census, exact postimages and unchanged contracts.

This source gate never accepts a Lean proof. Final-head mode also verifies the
fixture and donor ancestry; working-tree mode is an explicitly preparatory check.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
PREFIX = "verification/step4-pr333/integration-20261209/"
VERIFY = "verification/step4-pr333/"
RESEARCH_HOLD = {"S5.07c", "S5.07d", "S5.P11::quad-fixed",
                 "S5.P11::max-unbounded-standard", "S5.P11::max-unbounded-all-alpha"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def validate_manifest(inputs, routes):
    require(inputs["schema"] == "PR333_COMPOSITION_INPUTS_V1", "input schema")
    require(routes["schema"] == "PR333_COMPOSITION_UNIT_ROUTES_V1", "route schema")
    donors = inputs["donors"]
    require(len(donors) == 9 and len({d["commit"] for d in donors}) == 9, "nine distinct donors required")
    paths = inputs["paths"]
    require(len(paths) == 294 and len({r["path"] for r in paths}) == 294, "294 distinct donor paths required")
    require(all(r["mode"] == "100644" for r in paths), "nonregular donor mode")
    require(all(r["donor"] in {d["commit"] for d in donors} for r in paths), "unlisted donor")
    require(set(inputs["frozen_registry_blobs"]) == {VERIFY + name + ".json" for name in
            ("ADDED_PATHS", "CANDIDATES", "CONTRACTS", "RESEARCH_EXTENSION_CONTRACTS", "SOURCE_LOCK")},
            "frozen registry inventory differs")
    require(len(inputs["frozen_expected_blobs"]) == 136, "frozen expectation inventory differs")
    merged = {r["path"] for r in paths if r["accepted_blob"] != r["donor_blob"]}
    require(merged == {"verification/step4-pr333/replay_successor.py",
                       "verification/step4-pr333/test_replay_checks.py"}, "reviewed reconciliation denominator")
    units = routes["units"]
    require(len(units) == 186 and len({u["unit_id"] for u in units}) == 186, "186 distinct frozen units required")
    require(all(u["admission_changed"] is False and u["composed_source_qualification"] == "NOT_EVALUATED"
                for u in units), "authored routing must not assert execution or admission")
    native = routes["mandatory_native"]
    require((native["units"], native["roots"], native["native_host"], native["generic_host"])
            == (46, 48, 45, 3), "native denominator")
    required = native["effective_mappings"]
    require(len(required) == 48 and len({r["root"] for r in required}) == 48, "duplicate or missing native root")
    require(len({r["unit_id"] for r in required}) == 46, "missing native unit")
    available = {(r["unit_id"], r["root"], r["expected"], r["epoch"])
                 for u in units for r in u["effective_candidate_mappings"]}
    require(all((r["unit_id"], r["root"], r["expected"], r["epoch"]) in available for r in required),
            "native route differs from effective unit mapping")
    require(sum(r["epoch"] == "native" for r in required) == 45
            and sum(r["epoch"] == "generic" for r in required) == 3, "native epoch partition")
    require(inputs["proof_acceptance"] is False, "source provenance cannot accept proofs")
    require(inputs["claim_flags"] == routes["claim_flags"] ==
            ["RH_OPEN", "C1_OPEN", "STEP4_INDEPENDENT_SUPPLIER_OPEN"], "claim flags changed")


def validate_routes(inputs, routes, contracts_raw, candidates_raw, real_raw):
    """Recompute every routing field from the independently frozen records."""
    contracts, candidates, real = map(json.loads, (contracts_raw, candidates_raw, real_raw))
    require(routes["source_contracts_blob"] == git_blob(contracts_raw) ==
            inputs["frozen_registry_blobs"][VERIFY + "CONTRACTS.json"], "contract routing provenance")
    require(routes["source_candidates_blob"] == git_blob(candidates_raw) ==
            inputs["frozen_registry_blobs"][VERIFY + "CANDIDATES.json"], "candidate routing provenance")
    require(git_blob(real_raw) == "3d830d909064eb892e1b780503d6e8afe944f62b", "real-exponent contract changed")
    source_file, = real["source_blobs"]
    expected_override = {**real, "source_blob": git_blob(real_raw),
                         "source_commit": inputs["starting_pr_head"]["commit"],
                         "source_path": VERIFY + "S504D_REAL_CONTRACT.json"}
    require(routes["existing_s504d_override"] == expected_override, "real-exponent routing provenance")
    override = {"contract_version": real["contract_version"], "expected": real["expected"],
                "expected_blob": real["expected_blob"], "expected_file": real["expected_file"],
                "expected_freeze": real["expected_freeze"], "legacy_status": real["legacy"]["status"],
                "root": real["root"], "source_contract_blob": git_blob(real_raw), "source_file": source_file}
    effective = []
    for row in candidates["units"]:
        if row["unit_id"] == real["unit_id"]:
            row = {"epoch": "native", "expected": real["expected"], "file": source_file,
                   "owner": real["owner"], "root": real["root"],
                   "routing_basis": real["contract_version"], "unit_id": real["unit_id"]}
        effective.append(row)
    expected_units = []
    for unit in contracts["units"]:
        item = {"unit_id": unit["unit_id"], "owner": unit["owner"],
                "mandatory_support": unit["support_release_required"],
                "optional_research": unit["optional_research"],
                "support_alternative_group": unit["support_alternative_group"],
                "research_hold": unit["unit_id"] in RESEARCH_HOLD,
                "effective_candidate_mappings": [r for r in effective if r["unit_id"] == unit["unit_id"]],
                "existing_versioned_override": override if unit["unit_id"] == real["unit_id"] else None,
                "composed_source_qualification": "NOT_EVALUATED", "admission_changed": False}
        for key in ("role", "statement", "planned_file", "planned_root", "requires_proofs",
                    "requires_target_definitions", "target_definition", "target_definition_file"):
            item["frozen_" + key] = unit[key]
        item["frozen_epoch_label"] = unit["epoch"]
        expected_units.append(item)
    require(routes["units"] == expected_units, "effective unit routes differ from frozen source")
    census = {"units": len(expected_units),
              "owner_counts": dict(Counter(u["owner"] for u in contracts["units"])),
              "role_counts": dict(Counter(u["role"] for u in contracts["units"])),
              "supplier_role_counts": dict(Counter(u["owner"] for u in contracts["units"]
                                                    if u["role"] == "OPEN_SUPPLIER_TARGET")),
              "open_supplier_roles": sum(u["role"] == "OPEN_SUPPLIER_TARGET" for u in contracts["units"]),
              "not_a_count_of_independent_mathematical_problems": True}
    require(routes["frozen_census"] == census, "frozen census differs from original contracts")
    native_ids = {u["unit_id"] for u in contracts["units"]
                  if u["owner"] in {"s5", "s5-prefix"} and u["support_release_required"]}
    native = []
    for row in candidates["units"]:
        if row["unit_id"] not in native_ids:
            continue
        if row["unit_id"] == real["unit_id"]:
            row = {**row, "root": real["root"], "expected": real["expected"],
                   "file": source_file, "contract_version": real["contract_version"]}
        native.append(row)
    require(sorted(routes["mandatory_native"]["effective_mappings"], key=lambda r: r["root"]) ==
            sorted(native, key=lambda r: r["root"]),
            "native routes differ from frozen source")


# Exact post-integration compatibility repairs; original INPUTS.json stays frozen.
# The historical accepted postimages must still be authenticated at this head.
LATER_REPAIR_HEAD = "89c509ce4257c4ba5e19cd2c7c1ee93f423ca7c4"
LATER_REPAIRS = {
    "Zeta23Arithmetic/Research/Step4Compression/S3/SourceMatch.lean": ("b59f1487277b258bc1f2b930e3423056c3ede86c", "a3e9a3409a29fd479a515f9165fd48e964227f3f"),
    "Zeta23Arithmetic/Research/Step4Compression/Continuation/M43ActualBlocks.lean": ("81d76d67a130ea2116fd312397ee4d3c64d507ba", "b82b07aabe3967c9cb45dd84cb27614fe4e363ca"),
    "verification/step4-pr333/replay_successor.py": ("da54fef1692523b33f26acb23d1d71b9a67c7492", "db41964eb64d947e78a639194f8174366a6f2df0"),
    "verification/step4-pr333/test_replay_checks.py": ("7e58deeedd8065ca66c8ff1334cb3453809ac3a9", "3882cfdf4d6d0e16fbe515f51723cfbe9c0124e1"),
}


def verify_postimage(repo, read, path, digest):
    if path in LATER_REPAIRS:
        before, after = LATER_REPAIRS[path]
        require(digest == before, "historical accepted repair postimage differs: " + path)
        require(git(repo, "rev-parse", LATER_REPAIR_HEAD + ":" + path).decode().strip() == before,
                "historical accepted repair origin differs: " + path)
        require(git_blob(read(path)) == after, "reviewed successor repair differs: " + path)
    else:
        require(git_blob(read(path)) == digest, "composed or preserved postimage differs: " + path)


def verify(repo, head=None):
    repo = repo.resolve()
    revision = git(repo, "rev-parse", head or "HEAD").decode().strip()
    if head:
        require(revision == git(repo, "rev-parse", "HEAD").decode().strip(), "requested source is not checked-out HEAD")
        require(not git(repo, "status", "--porcelain", "--untracked-files=all"), "committed-source check requires clean source")
    read = (lambda path: git(repo, "show", revision + ":" + path)) if head else (lambda path: (repo / path).read_bytes())
    inputs = json.loads(read(PREFIX + "INPUTS.json"))
    routes = json.loads(read(PREFIX + "UNIT_ROUTES.json"))
    validate_manifest(inputs, routes)
    validate_routes(inputs, routes, read(VERIFY + "CONTRACTS.json"),
                    read(VERIFY + "CANDIDATES.json"), read(VERIFY + "S504D_REAL_CONTRACT.json"))
    lock = json.loads(read(VERIFY + "SOURCE_LOCK.json"))
    require(routes["epochs"] == {"host": lock["host"], "compact": {
                **lock["compact"], "lean_commit": "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"},
                "source_lock_changed": False}, "runtime epoch routing differs from frozen lock")
    for identity in [inputs["baseline"], inputs["starting_pr_head"], *inputs["donors"]]:
        require(git(repo, "rev-parse", identity["commit"] + "^{tree}").decode().strip() == identity["tree"],
                "recorded source tree differs: " + identity["commit"])
    expected_paths = {p for p in git(repo, "ls-tree", "-r", "--name-only", inputs["baseline"]["commit"],
                                     VERIFY + "expected/").decode().splitlines() if p.endswith(".lean")}
    require(set(inputs["frozen_expected_blobs"]) == expected_paths, "frozen expectation path set differs")
    for row in inputs["paths"]:
        verify_postimage(repo, read, row["path"], row["accepted_blob"])
        original = git(repo, "rev-parse", row["donor"] + ":" + row["path"]).decode().strip()
        require(original == row["donor_blob"], "donor identity differs: " + row["path"])
    for field in ("preserved_live_repairs", "frozen_registry_blobs", "frozen_expected_blobs"):
        for path, digest in inputs[field].items():
            verify_postimage(repo, read, path, digest)
            origin = inputs["starting_pr_head"]["commit"] if field == "preserved_live_repairs" else inputs["baseline"]["commit"]
            require(git(repo, "rev-parse", origin + ":" + path).decode().strip() == digest,
                    "preservation origin differs: " + path)
    contracts = json.loads(read("verification/step4-pr333/CONTRACTS.json"))
    frozen_units = contracts["units"]
    require({u["unit_id"] for u in routes["units"]} == {u["unit_id"] for u in frozen_units},
            "unit census differs from frozen CONTRACTS")
    ancestry = []
    if head:
        for ancestor in [inputs["starting_pr_head"]["commit"], LATER_REPAIR_HEAD, *inputs["required_fixture_ancestors"],
                         *(d["commit"] for d in inputs["donors"])]:
            git(repo, "merge-base", "--is-ancestor", ancestor, revision)
            ancestry.append(ancestor)
    return {"schema": "PR333_COMPOSITION_SOURCE_CHECK_V1", "status": "PASS_SOURCE_SCOPE_ONLY",
            "mode": "COMMITTED_HEAD" if head else "WORKING_TREE_PREPARATION",
            "commit": revision, "tree": git(repo, "rev-parse", revision + "^{tree}").decode().strip(),
            "donors": 9, "donor_paths": 294, "frozen_units": 186, "mandatory_native_roots": 48,
            "fixture_and_donor_ancestors": ancestry,
            "frozen_expectations": len(inputs["frozen_expected_blobs"]),
            "proof_acceptance": False, "canonical_admission": False, "independent_approval": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parents[2])
    parser.add_argument("--head", help="Exact committed revision; omit only for labelled preparatory checking")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    result = verify(args.repo, args.head)
    raw = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.out:
        require(args.out.resolve() != args.repo.resolve() and args.repo.resolve() not in args.out.resolve().parents,
                "execution evidence must be outside governed source")
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(raw)
    print(raw, end="")


if __name__ == "__main__":
    main()
