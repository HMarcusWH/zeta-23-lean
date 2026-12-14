#!/usr/bin/env python3
"""Complete the authenticated source-only Family003 projection and schedule."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys

from prepare_receiver_projection import imports, SEALED, VERIFY

UPSTREAM_SHA = "3d5c9d442fcc41632780e457f4a0b45c4088cf0c312ff1ad99234cb708e9526b"
BEFORE_TREE = "bfcc493ea4ec5071682badfba06ea30c0f40c2eb"
AFTER_TREE = "a780227cda98b7cd9fd3cde2ae50677014700aab"
RESTRICT = "RellichKondrachov/MeasureTheory/Function/LpSpace/Restrict.lean"
PROOF = "OAI.NumberTheory.DirichletL.Nonvanishing"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def oid(kind, raw):
    return hashlib.sha1(kind.encode() + b" " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def git(root, *args):
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_NO_REPLACE_OBJECTS="1", GIT_OPTIONAL_LOCKS="0")
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(root), *args], env=env)


def tree_hash(files):
    root = {}
    for path, (mode, raw) in files.items():
        node = root
        parts = path.split("/")
        for part in parts[:-1]:
            node = node.setdefault(part, {})
        node[parts[-1]] = (mode, raw)

    def build(node):
        result = b""
        for name in sorted(node, key=lambda x: (x + ("/" if isinstance(node[x], dict) else "")).encode()):
            entry = node[name]
            if isinstance(entry, dict):
                mode, digest = "40000", build(entry)
            else:
                mode, raw = entry
                digest = oid("blob", raw)
            result += mode.encode() + b" " + name.encode() + b"\0" + bytes.fromhex(digest)
        return oid("tree", result)
    return build(root)


def topo(roots, edges, nodes):
    done, active, result = set(), set(), []

    def visit(name):
        if name in done or name not in nodes:
            return
        require(name not in active, "import cycle: " + name)
        active.add(name)
        for dep in edges[name]:
            visit(dep)
        active.remove(name)
        done.add(name)
        result.append(name)
    for root in roots:
        visit(root)
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--source-repo", type=Path, required=True)
    cli.add_argument("--reference-repo", type=Path, required=True)
    cli.add_argument("--projection", type=Path, required=True)
    cli.add_argument("--upstream-work", type=Path, required=True)
    cli.add_argument("--upstream-receipt", type=Path, required=True)
    cli.add_argument("--out", type=Path, required=True)
    args = cli.parse_args()
    require(not args.out.exists(), "fresh schedule output required")
    require(git(args.source_repo, "rev-parse", "HEAD").decode().strip() == SEALED, "sealed source head differs")
    projection_raw = args.projection.read_bytes()
    project = json.loads(projection_raw)
    require(project["source_head"] == SEALED and project["source_count"] == 1198 and
            project["modified_source_count"] == 13 and not project["canonical_preparer_executed"], "projection identity")
    stage = Path(project["stage"])
    upstream_raw = args.upstream_receipt.read_bytes()
    require(sha(upstream_raw) == UPSTREAM_SHA, "upstream receipt differs")
    upstream = json.loads(upstream_raw)
    libraries = {"OAI": args.upstream_work / "upstream/lean", "PrimeNumberTheoremAnd": args.upstream_work / "PrimeNumberTheoremAnd",
                 "RellichKondrachov": args.upstream_work / "rellich-kondrachov"}
    require(git(libraries["OAI"].parent, "rev-parse", "HEAD").decode().strip() == upstream["revision"], "upstream commit")
    require(sha((libraries["OAI"] / "lake-manifest.json").read_bytes()) == upstream["manifest_sha256"], "upstream manifest")
    for package, root in (("PrimeNumberTheoremAnd", "PrimeNumberTheoremAnd"), ("rellich-kondrachov", "RellichKondrachov")):
        dep = upstream["dependencies"][package]
        require(git(libraries[root], "rev-parse", "HEAD").decode().strip() == dep["revision"], "external dependency revision")
        require(sha((libraries["OAI"] / "patches" / (package + "-lean4341.patch")).read_bytes()) == dep["patch_sha256"], "original patch bytes")
    auth = {}
    for relative in ("qualify_family003.py", "s3_direct.py", "replay_successor.py", "qualify_shared.py", "m36_policy.py",
                     "integration-20261209/analytic/qualify.py", "integration-20261209/analytic/checks.py",
                     "integration-20261209/analytic/scopes.json", "integration-20261209/analytic/compatibility/rellich-manifest.json",
                     "integration-20261209/analytic/compatibility/RellichRestrict.patch"):
        path = VERIFY + relative
        raw = git(args.source_repo, "show", SEALED + ":" + path)
        require(raw == (args.reference_repo / path).read_bytes(), "reference policy differs: " + path)
        auth[path] = {"git_blob": oid("blob", raw), "sha256": sha(raw)}
    manifest_path = VERIFY + "integration-20261209/analytic/compatibility/rellich-manifest.json"
    rellich = json.loads((args.reference_repo / manifest_path).read_bytes())
    require(rellich["original_patched_tree"] == BEFORE_TREE and rellich["effective_tree"] == AFTER_TREE, "Rellich tree policy")
    require(sha((args.reference_repo / (VERIFY + "integration-20261209/analytic/compatibility/RellichRestrict.patch")).read_bytes()) == rellich["patch_sha256"], "Rellich patch digest")
    original_rellich = libraries["RellichKondrachov"]
    files = {}
    for record in git(original_rellich, "ls-tree", "-r", "-z", BEFORE_TREE).split(b"\0"):
        if not record:
            continue
        header, path = record.split(b"\t")
        mode, kind, expected = header.decode().split()
        path = path.decode()
        require(kind == "blob" and mode in ("100644", "100755") and ".." not in Path(path).parts, "Rellich regular tree entry")
        raw = git(original_rellich, "cat-file", "blob", expected)
        require(oid("blob", raw) == expected and (original_rellich / path).read_bytes() == raw, "Rellich original tree/file mismatch")
        files[path] = (mode, raw)
    require(tree_hash(files) == BEFORE_TREE, "Rellich complete original tree hash")
    row = rellich["rows"][0]
    require(row["path"] == RESTRICT, "Rellich source population")
    mode, raw = files[RESTRICT]
    require(oid("blob", raw) == row["before_git_blob"] and sha(raw) == row["before_sha256"], "Rellich exact preimage")
    replacement = row["replacement"]
    a, b = replacement["before"].encode(), replacement["after"].encode()
    require(replacement["count"] == raw.count(a) == 3, "Rellich exact replacement count")
    after = raw.replace(a, b)
    require(oid("blob", after) == row["after_git_blob"] and sha(after) == row["after_sha256"], "Rellich exact postimage")
    files[RESTRICT] = (mode, after)
    require(tree_hash(files) == AFTER_TREE, "Rellich complete effective tree hash")
    effective_rellich = stage / "rellich-lean435"
    require(not effective_rellich.exists(), "fresh effective Rellich directory required")
    for path, (mode, raw) in files.items():
        target = effective_rellich / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
        target.chmod(int(mode[-3:], 8))
    external, ext_edges = {}, {}
    for module, expected in upstream["source_sha256"].items():
        relative = module.replace(".", "/") + ".lean"
        library = module.split(".", 1)[0]
        original = libraries[library] / relative
        raw = original.read_bytes()
        require(sha(raw) == expected, "external source changed: " + module)
        source_root = effective_rellich if library == "RellichKondrachov" else libraries[library]
        source = source_root / relative
        effective = source.read_bytes()
        effective_sha = row["after_sha256"] if relative == RESTRICT else expected
        require(sha(effective) == effective_sha, "effective external source changed: " + module)
        external[module] = {"source": str(source), "source_root": str(source_root), "original_sha256": expected,
                            "sha256": effective_sha, "bytes": len(effective), "library": library}
        ext_edges[module] = imports(effective)
    external_order = topo([PROOF], ext_edges, external)
    require(len(external_order) == len(external) == 2943, "actual external import closure differs from original authenticated cone")
    for module, entry in project["sources"].items():
        path = stage / "sources" / entry["path"]
        require(sha(path.read_bytes()) == entry["effective_sha256"], "receiver source changed: " + module)
    # Import unchanged central helpers only after exact committed-byte checks.
    sys.path[:0] = [str(args.reference_repo / VERIFY), str(args.reference_repo / (VERIFY + "integration-20261209/analytic"))]
    import qualify_family003 as family
    import checks
    spec = importlib.util.spec_from_file_location("unaltered_analytic_scope", args.reference_repo / (VERIFY + "integration-20261209/analytic/qualify.py"))
    central = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(central)
    scope = central.scope("family003")
    require(scope["roots"] == project["roots"] and scope["fixtures"] == project["fixtures"], "unchanged central scope mismatch")
    require(family.expected_source() == (stage / "fixtures/Family003Expected.lean").read_bytes(), "independent fixture source guard")
    probes = stage / "probes"
    require(not probes.exists(), "fresh generated probe directory required")
    probes.mkdir()
    (probes / "Family003Selector.lean").write_text(family.PROBE)
    module_set = {"Lean", family.CLOSED_RECEIVER, *(r["module"] for r in scope["roots"]), *(r["module"] for r in scope["fixtures"])}
    header = "".join("import " + m + "\n" for m in sorted(module_set))
    exact = header + checks.BINDER_HELPER + "\n".join(
        f"example : {r['expected']} := @{r['root']}\n" + checks.exact_probe(r["root"], r["expected"])
        + f"\nset_option pp.universes false\n#print axioms {r['root']}\n" for r in scope["roots"])
    (probes / "ExactTypes.lean").write_text(exact)
    base = header + checks.BINDER_HELPER + '''
namespace AnalyticControl
def Expected : Prop := ∀ P : Prop, P → P
def Wrong : Prop := ∀ P : Prop, P → False
def Extra : Prop := True → Expected
def Implicit : Prop := ∀ {P : Prop}, P → P
theorem actual (P : Prop) (h : P) : P := h
end AnalyticControl
'''
    (probes / "PositiveControl.lean").write_text(base + checks.exact_probe("AnalyticControl.actual", "AnalyticControl.Expected") + "\n#print axioms AnalyticControl.actual\n")
    for expected in ("Wrong", "Extra", "Implicit"):
        (probes / ("Negative" + expected + ".lean")).write_text(base + checks.exact_probe("AnalyticControl.actual", "AnalyticControl." + expected))
    negative = header + checks.BINDER_HELPER + '''
noncomputable section
def AnalyticControl.NoPrincipalException : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
    (7 / 8 : ℝ) < s.re → _root_.DirichletCharacter.LFunction χ s ≠ 0
'''
    (probes / "NegativePrincipalException.lean").write_text(negative + checks.exact_probe(scope["roots"][0]["root"], "AnalyticControl.NoPrincipalException"))
    fixture_imports = []
    for fixture in scope["fixtures"]:
        path = stage / "fixtures" / (fixture["module"].replace(".", "/") + ".lean")
        require(sha(path.read_bytes()) == fixture["sha256"], "literal fixture changed")
        fixture_imports.extend(imports(path.read_bytes()))
    fixture_order = topo(fixture_imports, project["imports"], project["sources"])
    candidate_order = topo([family.RECEIVER, family.CLOSED_RECEIVER], project["imports"], project["sources"])
    candidate_order = [x for x in candidate_order if x not in set(fixture_order)]
    require(len(set(fixture_order + candidate_order)) == len(project["sources"]), "unaccounted project source")
    steps = []

    def add(phase, module, source, source_root, options, expected_exit=0, check=None):
        steps.append({"index": len(steps), "phase": phase, "module": module, "source": str(source),
                      "source_root": str(source_root), "source_sha256": sha(source.read_bytes()), "lean_options": options,
                      "expected_exit": expected_exit, "check": check})

    def project_options(module):
        path = module.replace(".", "/") + ".lean"
        if module.startswith("Zeta23Arithmetic."):
            options = ["--tstack=400000", "-DmaxHeartbeats=4000000"]
            if not path.startswith("Zeta23Arithmetic/Research/Step4Compression/"):
                options += ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3", "-Dpp.unicode.fun=true"]
            return options
        return ["--tstack=400000", "-DmaxHeartbeats=800000"]
    for phase, order in (("fixture_dependencies", fixture_order),):
        for module in order:
            add(phase, module, stage / "sources" / project["sources"][module]["path"], stage / "sources", project_options(module))
    for f in scope["fixtures"]:
        add("literal_fixtures", f["module"], stage / "fixtures" / (f["module"] + ".lean"), stage / "fixtures", ["--tstack=400000", "-DmaxHeartbeats=800000"])
    for module in external_order:
        r = external[module]
        add("external_candidates", module, Path(r["source"]), Path(r["source_root"]),
            ["--tstack=400000", "-DmaxHeartbeats=800000", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dpp.unicode.fun=true"])
    for module in candidate_order:
        add("receiver_candidates", module, stage / "sources" / project["sources"][module]["path"], stage / "sources", project_options(module))
    add("composition", "Family003Selector", probes / "Family003Selector.lean", probes, [])
    add("six_root_checks", "ExactTypes", probes / "ExactTypes.lean", probes, [], check="six_exact_types_binders_axioms")
    add("positive_control", "PositiveControl", probes / "PositiveControl.lean", probes, [], check="positive_exact_types_binders_axioms")
    for name in ("Wrong", "Extra", "Implicit", "PrincipalException"):
        add("negative_controls", "Negative" + name, probes / ("Negative" + name + ".lean"), probes, [], 1,
            "binder_mismatch" if name == "Implicit" else "type_mismatch")
    require(not any(stage.rglob("*.olean")), "unexpected inherited project proof object")
    require(git(args.source_repo, "rev-parse", "HEAD").decode().strip() == SEALED, "source head changed")
    args.out.mkdir(parents=True)
    result = {"schema": "R3_FAMILY003_NARROW_EXECUTION_PLAN_V1", "status": "PREPARED_SOURCE_ONLY_NO_COMPILATION",
              "source_head": SEALED, "stage": str(stage), "reference_repo": str(args.reference_repo),
              "projection_path": str(args.projection), "projection_sha256": sha(projection_raw),
              "upstream_receipt_path": str(args.upstream_receipt), "upstream_receipt_sha256": UPSTREAM_SHA,
              "original_external_sources": len(external), "external_sources": external,
              "external_imports": ext_edges, "project_source_count": len(project["sources"]),
              "project_transformed_source_count": 13, "external_transformed_source_count": 1,
              "rellich": {"original_tree": BEFORE_TREE, "effective_tree": AFTER_TREE, "complete_files": len(files),
                          "effective_root": str(effective_rellich), "replacement_count": 3,
                          "original_bytes_preserved": True, "complete_tree_hash_verified": True,
                          "imported_modules": 15, "manifest_sha256": auth[manifest_path]["sha256"]},
              "roots": scope["roots"], "fixtures": scope["fixtures"], "policy_inputs": auth,
              "steps": steps, "source_only": True, "target_root_checks": 0, "proof_acceptance": False,
              "canonical_admission": False, "canonical_preparer_executed": False,
              "unchanged_central_scope_guard_passed": True, "independent_definition_source_guard_passed": True,
              "runtime_authentication": "SEPARATE_REQUIRED_GATE", "dependency_cache_authentication": "SEPARATE_REQUIRED_GATE",
              "closure": "NOT_RUN", "alternate_kernel": "NOT_RUN", "independent_repeat": "NOT_RUN"}
    (args.out / "execution-plan.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    from collections import Counter
    print(json.dumps({"status": result["status"], "project_sources": len(project["sources"]),
                      "external_sources": len(external), "rellich_complete_files": len(files),
                      "phase_counts": dict(Counter(x["phase"] for x in steps))}), flush=True)


if __name__ == "__main__":
    main()
