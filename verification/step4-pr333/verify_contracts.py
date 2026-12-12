"""Fail-closed, additive source/registry check. Not a proof verifier."""
import json, pathlib, re, subprocess
from intake_gate import validate_new_intake

HERE=pathlib.Path(__file__).resolve().parent
REPO=HERE.parent.parent
def require(condition, message):
    if not condition:
        raise ValueError(message)
def git(*args):
    return subprocess.check_output(["git","-C",str(REPO),*args]).decode().strip()
def load(name):
    return json.loads((HERE/name).read_text())
def validate_m29(candidates, paths):
    repair=load("M29_REPAIRS.json")
    require(repair["schema"]=="STEP4_PR333_M29_DIAGNOSTIC_REPAIR_V1"
            and repair["status"]=="REPAIR_CANDIDATE_UNCOMPILED"
            and not repair["proof_authority"] and repair["supplier_promotions"]==0
            and repair["original_contract_units"]==186,"M29 authority firewall")
    parent="df295b94c0fc1f56b8c609d5ff398499d0fde4a8"
    repaired="9e081a58ee709b899783f695970fcd55d40f44a7"
    require(repair["parent_m27"]==parent and repair["repaired_sources_commit"]==repaired,
            "M29 immutable source pins")
    for a,b in ((parent,repaired),(repaired,"HEAD")):
        subprocess.run(["git","-C",str(REPO),"merge-base","--is-ancestor",a,b],check=True)
    actual=set(git("diff","--name-only",parent,repaired).splitlines())
    require(actual==set(repair["changed_lean_sources"]) and len(actual)==30
            and all(p.endswith(".lean") and p in paths for p in actual),
            "M29 repair source population")
    for p in actual:
        require(git("rev-parse","HEAD:"+p)==git("rev-parse",repaired+":"+p),
                "M29 repaired source blob: "+p)
    metadata=set(git("diff","--name-only",repaired,"HEAD").splitlines())
    require(metadata==set(repair["metadata_delta"]) and metadata==set([".github/workflows/step4-pr333-m29-repair.yml","verification/step4-pr333/ADDED_PATHS.json","verification/step4-pr333/CANDIDATES.json","verification/step4-pr333/M29_REPAIRS.json","verification/step4-pr333/M29_REPAIR_NOTES.md","verification/step4-pr333/verify_contracts.py"]),
            "M29 metadata-only successor scope")
    for p in ("CONTRACTS.json","SOURCE_LOCK.json","RESEARCH_EXTENSION_CONTRACTS.json",
              "M15_M22_INTAKE.json","M23_INTAKE.json","M24_M26_INTAKE.json"):
        q="verification/step4-pr333/"+p
        require(git("rev-parse","HEAD:"+q)==git("rev-parse",parent+":"+q),
                "M29 historical record changed: "+q)
    orig=json.loads(git("show",parent+":verification/step4-pr333/CANDIDATES.json"))
    er=repair["expected_repairs"]
    require(len(er)==11 and all(r["kind"]=="LEXICAL_ONLY_REQUIRES_ELABORATION" for r in er.values()),
            "M29 expected correction inventory")
    for name,r in er.items():
        p="verification/step4-pr333/expected/"+name+".lean"
        require(orig["expected_type_sources"][name]==r["old"] and
                git("rev-parse",parent+":"+p)==git("rev-parse",r["old"]+":"+p) and
                git("rev-parse",repaired+":"+p)==git("rev-parse",r["new"]+":"+p),
                "M29 expected original/freeze identity: "+p)
        before=git("show",r["old"]+":"+p)
        after=git("show",r["new"]+":"+p)
        def normalize_lexical(s):
            return re.sub(r"\s+","",s).replace("«λs»","λs").replace("«λ»","λ")
        require(normalize_lexical(before)==normalize_lexical(after),"M29 non-lexical statement edit: "+p)
        orig["expected_type_sources"][name]=r["new"]
    require(orig==candidates,"M29 candidate mappings changed outside lexical freeze")
    old_paths=set(json.loads(git("show",parent+":verification/step4-pr333/ADDED_PATHS.json")))
    require(paths==old_paths|set(["verification/step4-pr333/M29_REPAIRS.json","verification/step4-pr333/M29_REPAIR_NOTES.md",".github/workflows/step4-pr333-m29-repair.yml"]),"M29 added-path population")
    record=repair["exact_prior_intake_replacement"]
    p="Zeta23Arithmetic/Research/Step4Compression/Continuation/M20MetricScalar.lean"
    require(record["path"]==p and record["original_blob"]=="0c7b159107d746c19d3bbbbb8b50a971deaca01c"
            and record["repaired_blob"]=="cf244d2fd45ee4debdc74501e919f186af1054f5"
            and git("rev-parse",parent+":"+p)==record["original_blob"]
            and git("rev-parse",repaired+":"+p)==record["repaired_blob"],
            "M29 exact M20 proof-body replacement")
    def headers(s):
        return re.findall(r"^theorem\s+.*?(?=\s*:=\s*by)",s,re.M|re.S)
    h0=headers(git("show",parent+":"+p))
    h1=headers(git("show",repaired+":"+p))
    require(len(h0)==2 and h0==h1,"M29 M20 declaration headers changed")
    require(record["expected_source"]==candidates["expected_type_sources"]["ContinuationScalarExpected"],
            "M29 M20 independent expected source changed")
    return record

def main():
    lock=load("SOURCE_LOCK.json")
    reg=load("CONTRACTS.json")
    candidates=load("CANDIDATES.json")
    base=lock["base_commit"]
    parent=lock["frozen_parent_head"]
    require(git("rev-parse",base+"^{tree}")==lock["base_tree"],"base tree")
    require(git("rev-parse",parent+"^{tree}")==lock["frozen_parent_tree"]==lock["base_tree"],"parent tree")
    subprocess.run(["git","-C",str(REPO),"merge-base","--is-ancestor",base,"HEAD"],check=True)
    require(git("rev-list","--parents","-n","1",base).split()[1:]==lock["merge_parents"],"merge parents")
    require(len(lock["reference_blobs"])==61,"anchor count")
    for path,blob in lock["reference_blobs"].items():
        require(git("rev-parse",base+":"+path)==git("rev-parse","HEAD:"+path)==blob,"anchor: "+path)
    diff=[row.split("\t") for row in git("diff","--name-status","--no-renames",base,"HEAD").splitlines()]
    require(all(len(row)==2 and row[0]=="A" for row in diff),"not additive")
    paths={row[1] for row in diff}
    require(paths==set(load("ADDED_PATHS.json")),"file inventory")
    for path in paths:
        require(git("ls-tree","HEAD","--",path).startswith("100644 blob "),"mode: "+path)
    rows=reg["units"]
    units={u["unit_id"]:u for u in rows}
    require(len(rows)==len(units)==186 and len({u["contract_id"] for u in rows})==155,"registry coverage")
    require(len({u["owner"] for u in rows})==13,"owner count")
    require(reg["claim"]==lock["claim"]=="RH_OPEN","claim firewall")
    require(not lock["private_corpus_published"],"private corpus")
    require(all(u["proof_status"] in {"NOT_COMPILED","OPEN","BLOCKED","NOT_CHECKED"} and u["proof_digest"] is None for u in rows),"uncompiled proof status")
    require(all(u["expected_type_digest"] is None for u in rows),"no preclaimed type qualification")
    require(all(x in units for u in rows for k in ("requires_proofs","requires_target_definitions") for x in u[k]),"dependencies")
    expected=candidates["expected_type_sources"]
    require({p.stem for p in (HERE/"expected").glob("*.lean")}==set(expected),"expected file inventory")
    for name,frozen in expected.items():
        subprocess.run(["git","-C",str(REPO),"merge-base","--is-ancestor",frozen,"HEAD"],check=True)
        path="verification/step4-pr333/expected/"+name+".lean"
        require(git("rev-parse","HEAD:"+path)==git("rev-parse",frozen+":"+path),"expected source changed: "+path)
    for correction in candidates["expected_source_corrections"]:
        path="verification/step4-pr333/expected/"+correction["file"]
        original=git("show",correction["original_commit"]+":"+path)
        amended=git("show",correction["corrected_commit"]+":"+path)
        require(re.sub(r"\bprefix\b","«prefix»",original)==amended,"challenge correction not purely lexical")
    roots=candidates["units"]
    partial=candidates["partial_receivers"]
    helpers=candidates["helper_checks"]
    extension=load("RESEARCH_EXTENSION_CONTRACTS.json")
    require(extension["claim"]=="RH_OPEN" and extension["c1"]=="C1_OPEN" and extension["independent_supplier"]=="OPEN","extension claim firewall")
    parents=extension["parents"]
    parent_ids={p["id"] for p in parents}
    require(len(parents)==len(parent_ids)==49,"extension parent inventory")
    require(extension["original_contract_count"]==186,"extension original unit count")
    require(all(not p["proof_authority"] and p["status"] in {"OPEN","BLOCKED","PARTIAL_SOURCE_UNCOMPILED","CANDIDATE_SOURCE_WRITTEN_UNCOMPILED"} for p in parents),"extension parent authority")
    require(next(p for p in parents if p["id"]=="S5.N18")["status"]=="OPEN","independent native supplier still open")
    require(next(p for p in parents if p["id"]=="S5.N19")["status"]=="BLOCKED","native terminal still blocked")
    eroots=extension["roots"]
    require(all(any(r["extension_id"]==p or r["extension_id"].startswith(p+".") for p in parent_ids) or r["extension_id"]=="S5.P04.harmonic" for r in eroots),"extension root belongs to parent or scoped original helper")
    require(all(any(r["extension_id"]==p["id"] or r["extension_id"].startswith(p["id"]+".") for r in eroots) for p in parents if p["status"] in {"PARTIAL_SOURCE_UNCOMPILED","CANDIDATE_SOURCE_WRITTEN_UNCOMPILED"}),"extension candidate mapping")
    require(len({r["extension_id"] for r in eroots})==len(eroots),"unique research extension roots")
    require(all(r["status"]=="EXTENSION_CANDIDATE_UNCOMPILED" and not r["proof_authority"] for r in eroots),"extension candidate status")
    all_roots=roots+partial+helpers+eroots
    require(len(all_roots)==len({r["root"] for r in all_roots}),"unique proof roots")
    ids={r["unit_id"] for r in roots}
    require(ids=={u["unit_id"] for u in rows if u["implementation_status"]=="CANDIDATE_SOURCE_WRITTEN_UNCOMPILED"},"candidate mapping")
    partial_ids={r["unit_id"] for r in partial}
    require(partial_ids=={u["unit_id"] for u in rows if u["implementation_status"]=="PARTIAL_SOURCE_RECEIVER_UNCOMPILED"},"partial mapping")
    alternative_ids={u for r in helpers for u in r["covers"]}
    require(alternative_ids=={u["unit_id"] for u in rows if u["implementation_status"]=="ALTERNATIVE_HELPER_UNCOMPILED"},"alternative mapping")
    require(not (ids & partial_ids or ids & alternative_ids or partial_ids & alternative_ids),"disjoint status sets")
    for r in all_roots:
        require(not r["proof_authority"],"proof authority")
        require(r["file"] in paths and (REPO/r["file"]).is_file(),"candidate source")
        require(r["epoch"] in {"generic","native","compact","calibration"},"epoch")
        require(r["expected"].split(".")[1]+"Expected" in expected,"expected source missing")
        if "unit_id" in r:
            u=units[r["unit_id"]]
            require(r["owner"]==u["owner"],"owner mismatch")
            require((r["epoch"]=="calibration") == (u["role"]=="CALIBRATION_PROOF"),"calibration scope")
            require(u["role"] in {"SUPPORT_PROOF","CONDITIONAL_PROOF","REQUIRED_SOURCE_JOIN_PROOF","CALIBRATION_PROOF"},"nonproof candidate role")
    require(all(r["status"]=="CANDIDATE_UNCOMPILED" for r in roots),"candidate status")
    require(all(r["status"]=="PARTIAL_SOURCE_RECEIVER" for r in partial),"partial status")
    require(all(r["status"]=="HELPER_CANDIDATE_UNCOMPILED" for r in helpers),"helper status")
    intake=load("M15_M22_INTAKE.json")
    require(intake["schema"]=="STEP4_PR333_M15_M22_INTAKE_V1" and not intake["proof_authority"]
            and intake["supplier_promotions"]==0 and intake["original_contract_units"]==186,
            "continuation authority")
    m23=load("M23_INTAKE.json")
    require(m23["schema"]=="STEP4_PR333_M23_INTAKE_V1" and not m23["proof_authority"]
            and m23["supplier_promotions"]==0 and m23["original_contract_units"]==186,
            "M23 authority")
    scope_roots=[r for r in helpers if r.get("replay_scope") in {"continuation","continuation-attributed"}]
    old_names=set(intake["expected_type_roots"])
    new_names=set(m23["expected_type_roots"])
    require(len(old_names)==16 and len(new_names)==9 and not old_names & new_names
            and len(scope_roots)==25 and {r["root"] for r in scope_roots}==old_names|new_names,
            "continuation root inventory")
    fragments=intake["compile_only_fragments"]
    fragment_names={r["root"] for r in fragments}
    require(len(fragments)==len(fragment_names)==4 and
            fragment_names==set(m23["fragment_expected_type_upgrades"]) and
            fragment_names<=new_names and
            all(r["file"] in paths and not r["proof_authority"] and
                r["status"]=="COMPILE_WITH_PARENT_EXACT_TYPE_PENDING" for r in fragments),
            "historic continuation fragment inventory")
    require(all(any(r["root"]==f["root"] and r["file"]==f["file"] and
                    r["source_class"]=="retained_source_fragment" for r in scope_roots) for f in fragments),
            "fragment exact-type upgrade scope")
    require(intake["candidate_bodies"]==len(old_names)+len(fragments)==20,
            "original continuation candidate count")
    require(m23["candidate_bodies"]==len(new_names-fragment_names)==5 and
            set(m23["new_body_roots"])==new_names-fragment_names,
            "M23 new body count")
    m29_replacement=validate_m29(candidates,paths)
    for record in (intake,m23):
        for p,blob in record["file_blobs"].items():
            if record is intake and p==m29_replacement["path"]:
                require(p in paths and blob==m29_replacement["original_blob"]
                        and git("rev-parse","HEAD:"+p)==m29_replacement["repaired_blob"],
                        "M29 historical M20 replacement mismatch")
            else:
                require(p in paths and git("rev-parse","HEAD:"+p)==blob,"continuation blob mismatch: "+p)
    for r in scope_roots:
        freeze=intake["expected_source_commit"] if r["root"] in old_names else m23["expected_source_commit"]
        require(not r["covers"] and expected[r["expected"].split(".")[1]+"Expected"]==freeze,
                "continuation type or registry scope")
        require((r.get("replay_scope")=="continuation-attributed")== (r.get("source_class")=="attributed"),
                "attributed refactor scope")
    intake27=load("M24_M26_INTAKE.json")
    intake27_summary=validate_new_intake(intake27,paths,helpers,expected,git,lambda p:(REPO/p).read_text())
    for p,b in intake27["tool_blobs"].items():
        require(p in paths and git("rev-parse","HEAD:"+p)==b,"M27 tool blob mismatch: "+p)
    attributed_files=set(intake27["attributed_modules"])
    attributed_modules={p.removesuffix(".lean").replace("/",".") for p in attributed_files}
    calibration_file="Zeta23/Step4Compression/Weighted/S2/Calibration.lean"
    calibration_module=calibration_file.removesuffix(".lean").replace("/",".")
    for p in paths:
        if p.endswith(".lean"):
            if p!=calibration_file:
                require(not re.search(r"^import\s+"+re.escape(calibration_module)+r"\s*$",(REPO/p).read_text(),flags=re.M),"historical calibration import: "+p)
            if p not in attributed_files:
                require(not any(re.search(r"^import\s+"+re.escape(mod)+r"\s*$",(REPO/p).read_text(),flags=re.M)
                    for mod in attributed_modules),"attributed refactor import: "+p)
            # A lexical guard only; compiler axiom audit is separate.
            src=(REPO/p).read_text()
            src=re.sub(r"/-.*?-/","",src,flags=re.S)
            src=re.sub(r"--[^\n]*","",src)
            require(not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b",src),"untrusted source marker: "+p)
    print(json.dumps({"status":"SOURCE_SCOPE_AND_INVENTORY_PASS","head":git("rev-parse","HEAD"),
                      "tree":git("rev-parse","HEAD^{tree}"),"added_paths":len(paths),
                      "units":186,"candidate_units":len(ids),"proof_roots":len(roots),
                      "partial_units":len(partial_ids),"alternative_units":len(alternative_ids),"helper_roots":len(helpers),"research_extension_roots":len(eroots),
                      "continuation_expected_roots":len(scope_roots),"continuation_compile_only_fragments":len(fragment_names-new_names),
                      "continuation_former_fragments_with_type_source":len(fragment_names & new_names),
                      "m24_m26_intake":intake27_summary,
                      "target_definition_units":sum(u["implementation_status"]=="TARGET_DEFINITION_SOURCE_WRITTEN_UNELABORATED" for u in rows),
                      "proof_authority":False},sort_keys=True))
if __name__=="__main__":
    main()
