"""The two reviewed arithmetic-window consumers, sharing one verification engine.

The default remains the original C1/generated-pair route.  The displacement
profile has its own root inventory, statement wrappers, and evidence identity.
There is deliberately no arbitrary profile-path or executable plugin option.
"""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT = "direct-window"
CHOICES = (DEFAULT, "displacement")
DISPLACEMENT_MANIFEST = {
    "schema": "DIRECT_DISPLACEMENT_ROUTE_V1",
    "route": "displacement",
    "terminal": "Zeta23.RHReference.riemannHypothesis_direct_displacement",
    "comparison_name": "direct_displacement_rh",
    "native_entry_modules": ["Zeta23.RHReference.DirectDisplacementClosure",
                             "Zeta23WindowArithmetic.PrincipalNormalization"],
    "terminal_entry_modules": ["Zeta23.RHReference.DirectDisplacementAdapter"],
    "root_manifest": "ROOTS.json",
    "audit_namespace": "DirectDisplacementAudit",
    "challenge_module": "DirectDisplacementChallenge",
    "solution_module": "DirectDisplacementSolution",
    "source_scope_module": "research.RHRC.integration.documentation_combined.direct_displacement_scope",
    "shared_source_lock": "verification/direct-arithmetic-window/SOURCE_LOCK.json",
    "acceptance_schema": "DIRECT_DISPLACEMENT_ACCEPTANCE_V1",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def profile(name=DEFAULT):
    require(name in CHOICES, "unknown verification route: " + str(name))
    legacy = name == DEFAULT
    home = HERE if legacy else HERE.parent / "direct-displacement"
    if not legacy:
        manifest = json.loads((home / "ROUTE.json").read_text(encoding="utf-8"))
        require(manifest == DISPLACEMENT_MANIFEST, "displacement route manifest differs from the reviewed profile")
    audit = "DirectWindowAudit" if legacy else "DirectDisplacementAudit"
    closure = "Zeta23.RHReference.CofinalEnergyClosure" if legacy else "Zeta23.RHReference.DirectDisplacementClosure"
    adapter = "Zeta23.RHReference.DirectWindowAdapter" if legacy else "Zeta23.RHReference.DirectDisplacementAdapter"
    solution = "DirectWindowSolution" if legacy else "DirectDisplacementSolution"
    challenge = "DirectWindowChallenge" if legacy else "DirectDisplacementChallenge"
    shared = "verification/direct-arithmetic-window/"
    own = shared if legacy else "verification/direct-displacement/"
    common_audits = [(shared + "AuditCore.lean", "DirectWindowAudit/Core.lean")]
    supplier_audits = common_audits + [(shared + "AuditSupplier.lean", "DirectWindowAudit/Supplier.lean")]
    native_audits = common_audits + [(own + "AuditNative.lean", audit + "/Native.lean")]
    terminal_audits = supplier_audits + [(own + "AuditNative.lean", audit + "/Native.lean"),
        (own + "AuditTerminal.lean", audit + "/Terminal.lean"),
        (own + "Expected.lean", audit + "/Expected.lean")]
    controls_audits = common_audits + [(shared + "SmokeFixtures.lean", "DirectWindowAudit/SmokeFixtures.lean"),
                                    (shared + "AuditSmoke.lean", "DirectWindowAudit/Smoke.lean")]
    if legacy:
        # Preserve the original terminal entry order and source inventory.
        terminal_audits = [*terminal_audits, *controls_audits[1:]]
    else:
        expected_native = (own + "ExpectedNative.lean", audit + "/ExpectedNative.lean")
        native_audits.append(expected_native)
        terminal_audits.append(expected_native)
    native_targets = [closure, "Zeta23WindowArithmetic.PrincipalNormalization"]
    if legacy:
        native_targets.append("Zeta23.RHReference.Step123MomentHandoffAudit")
    native_targets.append("DirectWindowAudit.Core")
    return {
        "name": name, "legacy": legacy, "home": home, "source_prefix": own,
        "roots_path": home / "ROOTS.json", "config_path": home / "comparator/config.json",
        "stock_module": adapter,
        "terminal": ("Zeta23.RHReference.riemannHypothesis_direct_arithmetic_windows" if legacy
                     else DISPLACEMENT_MANIFEST["terminal"]),
        "comparison_name": "direct_window_rh" if legacy else "direct_displacement_rh",
        "challenge_module": challenge, "solution_module": solution, "audit_namespace": audit,
        "source_scope_module": ("research.RHRC.integration.documentation_combined.direct_window_scope" if legacy
                                else DISPLACEMENT_MANIFEST["source_scope_module"]),
        "roots": {"supplier": ["Zeta23WindowArithmetic.PrincipalWindowSupply"],
                  "native": [closure, "Zeta23WindowArithmetic.PrincipalNormalization"],
                  "terminal": [adapter], "controls": []},
        "audit_sources": {"supplier": supplier_audits, "native": native_audits,
                          "terminal": terminal_audits, "controls": controls_audits},
        "proof_targets": {"supplier-frontier": ["Zeta23WindowArithmetic.PrincipalWindowSupply", "DirectWindowAudit.Core"],
                          "native-frontier": native_targets,
                          "common-terminal": [adapter, solution, "DirectWindowAudit.Core"]},
        "audit_paths": {"supplier-frontier": "DirectWindowAudit/Supplier.lean",
                        "native-frontier": audit + "/Native.lean", "common-terminal": audit + "/Terminal.lean"},
        "expected_paths": {"native-frontier": [] if legacy else [audit + "/ExpectedNative.lean"],
                           "common-terminal": [audit + "/Expected.lean"]},
        "stage_schema": "DIRECT_WINDOW_STAGE_V1" if legacy else "DIRECT_DISPLACEMENT_STAGE_V1",
        "qualification_schema": "DIRECT_WINDOW_QUALIFICATION_V1" if legacy else "DIRECT_DISPLACEMENT_QUALIFICATION_V1",
        "acceptance_schema": "DIRECT_WINDOW_ACCEPTANCE_V1" if legacy else "DIRECT_DISPLACEMENT_ACCEPTANCE_V1",
    }


def identity_sources(selected):
    if selected["legacy"]:
        return []
    return ["verification/direct-displacement/ROUTE.json",
            "verification/direct-displacement/ROOTS.json",
            "verification/direct-displacement/comparator/config.json",
            *["verification/direct-arithmetic-window/" + name for name in
              ("routes.py", "stage.py", "run.py", "evidence.py", "controls.py", "AuditCore.lean")]]


def identity(selected):
    if selected["legacy"]:
        return {}
    comparator_config(selected)
    repo = HERE.parents[1]
    runtime = {path: digest(repo / path) for path in identity_sources(selected)[3:]}
    return {"route": selected["name"],
            "route_manifest_sha256": digest(selected["home"] / "ROUTE.json"),
            "route_roots_sha256": digest(selected["roots_path"]),
            "route_comparator_sha256": digest(selected["config_path"]),
            "route_runtime_sha256": hashlib.sha256(json.dumps(runtime, sort_keys=True).encode()).hexdigest()}


def comparator_config(selected):
    value = json.loads(selected["config_path"].read_text(encoding="utf-8"))
    if selected["legacy"]:
        return value
    shared = json.loads((HERE / "comparator/config.json").read_text(encoding="utf-8"))
    require(set(value) == {"challenge_module", "solution_module", "theorem_names", "permitted_axioms", "external_kernels"}
            and value["challenge_module"] == selected["challenge_module"]
            and value["solution_module"] == selected["solution_module"]
            and value["theorem_names"] == [selected["comparison_name"]],
            "displacement comparator target differs from the reviewed route")
    require(len(value["permitted_axioms"]) == 3 and
            set(value["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
            and value["external_kernels"] == shared["external_kernels"],
            "displacement comparator changes the shared axiom/kernel policy")
    return value


def validate_identity(value, selected):
    expected = identity(selected)
    present = {key: value[key] for key in value if key == "route" or key.startswith("route_")}
    require(present == expected, "verification route identity mismatch")


def validate_source_policy(value, source, selected):
    # Proof consumers and governed source epochs are independent selections:
    # the spectral consumer remains valid on an authenticated displacement child.
    schemas = {"RHRC_DIRECT_WINDOW_SOURCE_INSPECTION_V1", "RHRC_DIRECT_DISPLACEMENT_SOURCE_INSPECTION_V1"}
    if not selected["legacy"]:
        schemas = {"RHRC_DIRECT_DISPLACEMENT_SOURCE_INSPECTION_V1"}
    schemas.add("RHRC_INTEGRATED_PROOF_STACK_SOURCE_V1")
    require(value.get("schema") in schemas and value.get("status") == "PASS_SOURCE_SCOPE_ONLY",
            "wrong candidate source policy for verification route")
    require((value.get("checked_commit"), value.get("checked_tree")) == (source["head"], source["tree"]),
            "candidate source policy checked a different head/tree")


def copied_manifest():
    return copy.deepcopy(DISPLACEMENT_MANIFEST)
