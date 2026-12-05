"""Exact December editorial and documentation successor; no proof admission."""
from hashlib import sha256, sha1
import json
import re

from . import merge_all_scope as integrated
from . import source_scope as combined
from . import round7_minimum_sufficient_scope_v8 as historical_scope
from ..documentation_2026_11_26.archive_scope import git, tree
from ..opica_composition.canonical import load_bytes, require

BASE = "a8f2c5930e79a26657fffeabb6833f68ba0d917b"
BASE_TREE = "9d20fb60fd48d0645dce3ba6ea985081c782ae8e"
ARCHIVE = "1da0bcb38aad454cb84682053bccc2118dcfe065"
ARCHIVE_TREE = "ccaed3f53062b44ea1120eb053ac2ea171eadc90"
ARCHIVE_HEAD = "08a7e21c49abd43861184e1a7f422092a679230a"
DOCS = "06ec6e0d4f8c338b7a813c4173984dda288500c8"
DOCS_TREE = "9343c41857d8be2781f633f80719e72fdaf1ee38"
SCHEMA = "RHRC_DECEMBER_EDITORIAL_SOURCE_V1"
SELF = "research/RHRC/integration/documentation_combined/december_editorial_scope.py"
POLICY = "research/RHRC/integration/documentation_combined/DECEMBER_EDITORIAL_SCOPE.json"
POLICY_SHA256 = "21a53d4ae5c494717ce6dca65d821c0f0f8109a7ec5776b9e3a4ef73b62c2ffd"
REGULAR = ("100644", "blob")
ARCHIVE_ADDED = {
    "papers/2026-12-04/01-Complete_Two_Translate_Detectors_for_Off_Critical_Zeros_in_Weil_s_Quadratic_Form_Theorem_Core.pdf",
    "papers/2026-12-04/02-Explicit_Gram_Witnesses_for_Off_Critical_Pair_Blocks_in_Finite_Weil_Quadratic_Forms.pdf",
    "papers/2026-12-04/03-Exact_Normalization_Reconciliation_in_the_Finite_Weil_CCM_Matrix.pdf",
    "papers/2026-12-04/04-A_Scalar_Defect_Reduction_for_Finite_Weil_CCM_Dictionaries.pdf",
    "papers/2026-12-04/05-First_Bad_Cubic_Rigidity_and_Source_Explicit_Cross_Parity_Secular_Transfer_in_the_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/06-Log_Cover_Determinant_Rigidity_and_Regular_First_Bad_Negative_Energy_in_the_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/07-Persistent_Finite_Detection_of_Off_Critical_Zeros_in_the_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/08-Zero_Shift_Source_Rigidity_and_Kernel_Annihilation_in_the_Finite_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/09-Cross_Parity_Source_Secular_Rigidity_at_a_First_Bad_Finite_Weil_State.pdf",
    "papers/2026-12-04/10-Moment_Jet_Rigidity_and_Exact_Riesz_Boundary_Recurrences_in_the_Finite_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/11-One_Coefficient_Cross_Parity_Rigidity_and_Resolvent_Source_Coupling_in_the_Finite_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/12-Retained_Real_Cross_Parity_Geometry_and_Gamma_Escape_Rigidity_in_the_Finite_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/13-True_Ground_Source_Arithmetic_Rigidity_in_the_Finite_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/14-Canonical_First_Crossing_Shell_Rigidity_in_the_Finite_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/15-Fixed_Dimension_Ground_Contact_Forced_by_an_Off_Critical_Zero_in_the_Finite_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/16-Second_Order_Prime_Seam_Regularity_in_the_Finite_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/17-Inherited_Stationarity_and_Optimized_Schur_Curvature_at_Canonical_Weil_CCM_First_Crossings.pdf",
    "papers/2026-12-04/18-Global_Arithmetic_Derivative_Transport_and_Contact_Saturation_in_the_Canonical_Finite_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/19-Signed_Fourier_Gap_Rigidity_Negative_Mass_Budgets_and_Noncompact_Weighted_Arithmetic_Mixing.pdf",
    "papers/2026-12-04/20-Exact_Parity_Inertia_Moment_Filtration_and_Finite_Sign_Rigidity_for_Weil_CCM_Source_Forms.pdf",
    "papers/2026-12-04/21-Actual_Zero_Co_Poisson_Measures_Self_Dual_Profiles_and_First_Cell_Sign_Obstructions.pdf",
    "papers/2026-12-04/22-Controlled_Near_Sharp_Fourier_Gaps_Self_Dual_Dilation_Defects_and_Escape_from_Order_Zero_Measures.pdf",
    "papers/2026-12-04/23-Corrected_Native_Source_Transforms_Double_Exponential_Localization_and_Logarithmic_Window_Arithmetic_Observation.pdf",
    "papers/2026-12-04/24-Arithmetic_Sawtooth_Forcing_Stieltjes_Resolvents_and_Spectral_Sampling_of_Zeta_Zero_Profiles.pdf",
    "papers/2026-12-04/25-Nonlinear_Fourier_Duality_Defects_and_the_Failure_of_Lattice_Repair.pdf",
    "papers/2026-12-04/26-Multiplicity_Sensitive_Native_Residual_Bounds_and_Terminal_Memory_Costs.pdf",
    "papers/2026-12-04/27-Exact_Logarithmic_Window_Energy_Growth_of_Native_Arithmetic_Fields.pdf",
    "papers/2026-12-04/28-Finite_Quadratic_Rigidity_and_Lattice_Non_Repair_for_Actual_Zeta_Zero_Profiles.pdf",
    "papers/2026-12-04/29-Multiplicity_Sensitive_Co_Poisson_Zero_Jets_Confluent_Independence_and_Quantitative_Finite_Span_Sign_Rigidity.pdf",
    "papers/2026-12-04/30-Native_Causal_Probes_Finite_Gram_Geometry_and_Certified_Regional_Zeta_Zero_Exclusion.pdf",
    "papers/2026-12-04/31-Critical_Boundary_Multiplicity_and_Source_Visibility_Costs_in_a_Fixed_Causal_Zeta_Approximation_Problem.pdf",
    "papers/2026-12-04/32-A_Fixed_Causal_Zeta_Filter_and_an_Exact_Four_Column_Certificate.pdf",
    "papers/2026-12-04/33-Finite_Prefix_Rigidity_and_Raw_Filtered_Separation_in_a_Fixed_Causal_Zeta_Dictionary.pdf",
    "papers/2026-12-04/34-Confluent_Laplace_Jet_Geometry_and_Strict_Conjugate_Pair_Bounds_for_a_Fixed_Causal_Zeta_Operator.pdf",
    "papers/2026-12-04/35-Cofinal_Two_Parity_Instability_and_First_Simultaneous_Pole_Neutral_Cutoffs_in_the_Canonical_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/36-Grouped_Signed_Spectral_Residues_and_Source_Visibility_Rigidity_in_the_Finite_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/37-Exact_Chebyshev_Discrepancy_and_Concentration_Priced_Source_Tests_in_the_Canonical_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/38-Complete_Finite_to_Smooth_Schur_Transport_and_Quartic_Error_Rigidity_in_the_Canonical_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/39-Exact_Ground_Arithmetic_and_Branch_Complete_Source_Rigidity_in_the_Canonical_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/40-Joint_Quartic_Ground_Synchronization_Newborn_Spectral_Complements_and_Source_Visibility_in_the_Canonical_Weil_CCM_Hierarchy.pdf",
    "papers/2026-12-04/MANIFEST.json",
    "papers/2026-12-04/README.md",
    "papers/2026-12-04/RELEASE_PROOFREAD.md",
    "papers/2026-12-04/editorial-sources/01.tex",
    "papers/2026-12-04/editorial-sources/02.tex",
    "papers/2026-12-04/editorial-sources/03.tex",
    "papers/2026-12-04/editorial-sources/04.tex",
    "papers/2026-12-04/editorial-sources/05.tex",
    "papers/2026-12-04/editorial-sources/06.tex",
    "papers/2026-12-04/editorial-sources/07.tex",
    "papers/2026-12-04/editorial-sources/08.tex",
    "papers/2026-12-04/editorial-sources/09.tex",
    "papers/2026-12-04/editorial-sources/10.tex",
    "papers/2026-12-04/editorial-sources/11.tex",
    "papers/2026-12-04/editorial-sources/12.tex",
    "papers/2026-12-04/editorial-sources/13.tex",
    "papers/2026-12-04/editorial-sources/14.tex",
    "papers/2026-12-04/editorial-sources/15.tex",
    "papers/2026-12-04/editorial-sources/16.tex",
    "papers/2026-12-04/editorial-sources/17.tex",
    "papers/2026-12-04/editorial-sources/18.tex",
    "papers/2026-12-04/editorial-sources/19.tex",
    "papers/2026-12-04/editorial-sources/20.tex",
    "papers/2026-12-04/editorial-sources/21.tex",
    "papers/2026-12-04/editorial-sources/22.tex",
    "papers/2026-12-04/editorial-sources/23.tex",
    "papers/2026-12-04/editorial-sources/24.tex",
    "papers/2026-12-04/editorial-sources/25.tex",
    "papers/2026-12-04/editorial-sources/26.tex",
    "papers/2026-12-04/editorial-sources/29.tex",
    "papers/2026-12-04/editorial-sources/30.tex",
    "papers/2026-12-04/editorial-sources/34.tex",
    "papers/2026-12-04/editorial-sources/40.tex",
    "papers/2026-12-04/master/Canonical_Weil_Editable_Source.zip",
    "papers/2026-12-04/master/Canonical_Weil_Formal_Supplement.pdf",
    "papers/2026-12-04/master/Canonical_Weil_Independent_Review_2026-12-04.md",
    "papers/2026-12-04/master/Canonical_Weil_Journal.pdf",
    "papers/2026-12-04/master/Canonical_Weil_Manuscript_Lean_Correspondence_2026-12-04.md",
    "papers/2026-12-04/master/Canonical_Weil_Release_Proofread.md",
    "papers/2026-12-04/master/Canonical_Weil_Short_Version.pdf",
    "papers/2026-12-04/master/Canonical_Weil_Short_Version.tex",
    "papers/2026-12-04/master/Canonical_Weil_Statement_Map_2026-12-04.csv",
    "papers/2026-12-04/master/MANIFEST.json",
    "papers/2026-12-04/master/Publication_Link_Audit.md",
    "papers/2026-12-04/master/Publication_Readiness.md",
    "papers/2026-12-04/master/README.md",
    "papers/2026-12-04/master/REPRODUCE.md",
    "papers/2026-12-04/master/companion-download/README.md",
    "papers/2026-12-04/master/companion-download/assemble_companion.py",
    "papers/2026-12-04/master/companion-download/part-00.bin",
    "papers/2026-12-04/master/companion-download/part-01.bin",
    "papers/2026-12-04/master/companion-download/part-02.bin",
    "papers/2026-12-04/master/companion-download/part-03.bin",
    "papers/2026-12-04/master/companion-download/part-04.bin",
    "papers/2026-12-04/master/companion-download/part-05.bin",
    "papers/2026-12-04/master/companion-download/part-06.bin",
}
ARCHIVE_EDITED = {
    "docs/CURRENT_STATE.md",
    "papers/README.md",
}
DOCS_ADDED = {
    "docs/DOCUMENTATION_AUDIT_2026-12-05.md",
    "verification/README.md",
}
DOCS_EDITED = {
    "AGENTS.md",
    "AUDIT.md",
    "CITATION.cff",
    "FORK_NOTES.md",
    "README.md",
    "docs/AGENT_GUIDE.md",
    "docs/CURRENT_STATE.md",
    "docs/EXAMPLES.md",
    "docs/FRAMEWORKS.md",
    "docs/MATHEMATICAL_GLOSSARY.md",
    "docs/PROJECT_GUIDE.md",
    "docs/REPOSITORY_MAP.md",
    "docs/REPRODUCIBILITY.md",
    "docs/RESULTS_AND_FORMALIZATION.md",
    "docs/REUSABLE_COMPONENTS.md",
    "docs/compact-window-post-green.md",
    "docs/compact-window-repair.md",
    "docs/direct-arithmetic-window.md",
    "docs/direct-displacement.md",
    "docs/master-paper-generalizations.md",
    "papers/2026-12-04/README.md",
    "papers/2026-12-04/RELEASE_PROOFREAD.md",
    "papers/2026-12-04/master/Canonical_Weil_Manuscript_Lean_Correspondence_2026-12-04.md",
    "papers/2026-12-04/master/Publication_Link_Audit.md",
    "papers/2026-12-04/master/Publication_Readiness.md",
    "papers/2026-12-04/master/README.md",
    "papers/2026-12-04/master/REPRODUCE.md",
    "papers/2026-12-04/master/companion-download/README.md",
    "papers/README.md",
    "research/RHRC/CURRENT_RESEARCH_PLAN.md",
    "research/RHRC/DOCUMENTATION_AUTHORITY.md",
    "research/RHRC/README.md",
    "research/RHRC/countermodels/README.md",
    "research/RHRC/ffbbp/README.md",
    "research/RHRC/graph/OPICA_FOLLOWUP_CURRENT_STATE.md",
    "research/RHRC/graph/README.md",
    "research/RHRC/integration/README.md",
    "research/RHRC/integration/documentation_2026_11_21/README.md",
    "research/RHRC/integration/opica_composition/README.md",
    "research/RHRC/integration/opica_round4/README.md",
    "research/RHRC/integration/opica_round4/arithmetic_frontier/README.md",
    "research/RHRC/integration/opica_round6/README.md",
    "research/RHRC/ool/README.md",
    "research/RHRC/permansson/README.md",
}
REPAIR_ADDED = {
    "research/RHRC/integration/documentation_combined/december_editorial_scope.py",
    "research/RHRC/integration/documentation_combined/test_december_editorial_scope.py",
    "research/RHRC/integration/documentation_combined/december_editorial_canonical.py",
    ".github/workflows/december-editorial-canonical.yml",
}
REPAIR_EDITED = {
    "research/RHRC/integration/documentation_combined/merge_all_scope.py",
    "research/RHRC/graph/FILE_CLASSES.json",
}

def delta(before, after, added, edited, active):
    require(before.keys() <= after.keys(), "Editorial removed a historical path")
    require(after.keys() - before.keys() == added, "Editorial added inventory differs")
    require({p for p in before if before[p] != after[p]} == edited,
            "Editorial edited inventory differs")
    require(active.isdisjoint(added | edited), "Editorial source overlaps canonical products")
    require(all(after[p][:2] == REGULAR for p in added | edited),
            "Editorial non-regular source object")

def classify(authored, current, active, protected, template, validator, digest):
    require(POLICY not in authored and current.keys() == authored.keys() | {POLICY},
            "Editorial sealed path inventory differs")
    require(protected <= active and current[POLICY][:2] == current[SELF][:2] == REGULAR,
            "Editorial protected inventory or seal mode differs")
    zero = ('POLICY_SHA256 = "' + "0"*64 + '"\n').encode("ascii")
    pin = ('POLICY_SHA256 = "' + digest + '"\n').encode("ascii")
    require(re.fullmatch(r"[0-9a-f]{64}", digest) and digest != "0"*64
            and template.count(zero) == 1 and validator == template.replace(zero, pin),
            "Editorial validator differs from sealed template")
    mutable = active - protected
    changed = {p for p in authored if p != SELF and authored[p] != current[p]}
    require(changed <= mutable and all(current[p][:2] == REGULAR for p in changed),
            "Editorial modified protected source or compiler evidence")
    return sorted(changed)

def read_blob(repo, inventory, path):
    return git(repo, "cat-file", "blob", inventory[path][2])

def verify_papers(repo, archive):
    root = "papers/2026-12-04/"
    data = load_bytes(read_blob(repo, archive, root + "MANIFEST.json"))
    entries = data["files"]
    pdfs = {p for p in ARCHIVE_ADDED if p.startswith(root) and "/" not in p[len(root):]
            and p.endswith(".pdf")}
    require(data["archive_date"] == "2026-12-04" and len(entries) == data["total_pdf_files"] == 40
            and {e["path"] for e in entries} == pdfs, "Editorial archive PDF population differs")
    total = 0
    for e in entries:
        raw = read_blob(repo, archive, e["path"])
        require(archive[e["path"]][2] == e["git_blob_sha1"]
                and len(raw) == e["size_bytes"] and sha256(raw).hexdigest() == e["sha256"],
                "Editorial PDF bytes differ: " + e["path"])
        total += len(raw)
    require(total == data["total_pdf_bytes"] == 26291480, "Editorial archive byte count differs")
    master = root + "master/"
    info = load_bytes(read_blob(repo, archive, master + "MANIFEST.json"))
    require(info["archive_date"] == "2026-12-04" and {r["name"] for r in info["files"]} == {
        "Canonical_Weil_Journal.pdf", "Canonical_Weil_Companion.pdf",
        "Canonical_Weil_Formal_Supplement.pdf", "Canonical_Weil_Short_Version.pdf"}
        and len(info["files"]) == 4, "Master PDF manifest differs")
    for e in info["files"]:
        if e["name"] == "Canonical_Weil_Companion.pdf":
            raw = b"".join(read_blob(repo, archive, master + f"companion-download/part-{i:02}.bin")
                           for i in range(7))
        else:
            raw = read_blob(repo, archive, master + e["name"])
        blob = sha1(f"blob {len(raw)}\0".encode("ascii") + raw).hexdigest()
        require(blob == e["git_blob_sha1"] and len(raw) == e["bytes"]
                and sha256(raw).hexdigest() == e["sha256"], "Master PDF bytes differ: " + e["name"])
    return {"pdf_count": 40, "pdf_bytes": total, "master_pdf_count": 4}

def inspect(repo, head):
    for ref, want in ((BASE, BASE_TREE), (ARCHIVE, ARCHIVE_TREE),
                      (ARCHIVE_HEAD, ARCHIVE_TREE), (DOCS, DOCS_TREE)):
        require(combined.value(repo, "rev-parse", ref + "^{tree}") == want,
                "Editorial pinned tree differs: " + ref)
    require(combined.value(repo, "show", "-s", "--format=%P", ARCHIVE).split() == [BASE, ARCHIVE_HEAD]
            and combined.value(repo, "show", "-s", "--format=%P", DOCS) == ARCHIVE,
            "Editorial merge/documentation ancestry differs")
    git(repo, "merge-base", "--is-ancestor", DOCS, head)
    history = historical_scope.inspect(repo, BASE)
    legacy, active, _ = integrated.baseline(repo)
    require(len(active) == 77 and len(integrated.REGISTERED_SHARDS) == 16
            and integrated.REGISTERED_SHARDS <= active, "Editorial canonical inventory differs")
    old, archive, docs, current = (tree(repo, r) for r in (BASE, ARCHIVE, DOCS, head))
    delta(old, archive, ARCHIVE_ADDED, ARCHIVE_EDITED, active)
    delta(archive, docs, DOCS_ADDED, DOCS_EDITED, active)
    papers = verify_papers(repo, archive)
    require(POLICY in current and SELF in current, "Editorial seal missing")
    raw = read_blob(repo, current, POLICY)
    require(sha256(raw).hexdigest() == POLICY_SHA256, "Editorial policy digest differs")
    policy = load_bytes(raw)
    require(set(policy) == {"schema", "base", "archive", "docs", "authored", "authored_tree"}
            and (policy["schema"],policy["base"],policy["archive"],policy["docs"])
            == (SCHEMA,BASE,ARCHIVE,DOCS), "Editorial policy identity differs")
    authored_head = policy["authored"]
    require(isinstance(authored_head, str) and re.fullmatch(r"[0-9a-f]{40}", authored_head),
            "Editorial authored commit invalid")
    require(combined.value(repo, "show", "-s", "--format=%P", authored_head) == DOCS
            and combined.value(repo, "rev-parse", authored_head + "^{tree}") == policy["authored_tree"],
            "Editorial authored tree or parent differs")
    git(repo, "merge-base", "--is-ancestor", authored_head, head)
    authored = tree(repo, authored_head)
    delta(docs, authored, REPAIR_ADDED, REPAIR_EDITED, active)
    changed = classify(authored, current, active, integrated.REGISTERED_SHARDS,
                       read_blob(repo, authored, SELF), read_blob(repo, current, SELF), POLICY_SHA256)
    added = set(history["delta"]["added"]) | ARCHIVE_ADDED | DOCS_ADDED | REPAIR_ADDED | {POLICY}
    edited = (set(history["delta"]["edited"]) | ARCHIVE_EDITED | DOCS_EDITED | REPAIR_EDITED) - added
    history.update(checked_commit=head, checked_tree=combined.value(repo,"rev-parse",head+"^{tree}"),
                   path_policy=POLICY_SHA256, editorial_source_epoch=SCHEMA, editorial_base=BASE,
                   editorial_archive=ARCHIVE, editorial_docs=DOCS, editorial_proof_acceptance=False,
                   editorial_paper_bytes=papers, editorial_generated_continuation=changed,
                   generated_freshness="SEPARATE_CANONICAL_CHECK_REQUIRED",
                   delta={"added":sorted(added),"edited":sorted(edited),"deleted":[],
                          "generated":sorted(p for p in active if current[p]!=legacy[p])})
    return history
