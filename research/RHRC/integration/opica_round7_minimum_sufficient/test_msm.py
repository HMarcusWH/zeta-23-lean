import unittest
from .policy import check_contract,read,targets
from .freeze import choose_union
from .benchmark import trial_keys
from .dispositions_v2 import complete_search,qualification_schedule
from .corpus_input_v2 import checked_path,assemble_shards,APPROVAL
from ..opica_round7_unified_compression.receipt_catalog_v2 import effective_catalog,CORRECTIONS,ACTUAL_TREE,BAD_TREE
from ..opica_round7_unified_compression.named_replay import original_expression
from ..opica_round7_unified_compression.common import HERE as BASE,load
from pathlib import Path
import tempfile
import copy

class MSMContracts(unittest.TestCase):
    def test_exchange_base_identity(self):
        from .harvest import check_exchange_base_identity
        base={"discovery_sha256":"a"*64}
        gate={"MSM_PROVIDER_GENERATIONS":{"status":"PASS","evidence":{"base_sha256":"a"*64}}}
        check_exchange_base_identity(base,gate)
        gate["MSM_PROVIDER_GENERATIONS"]["evidence"]["base_sha256"]="b"*64
        with self.assertRaisesRegex(ValueError,"base discovery identity"):
            check_exchange_base_identity(base,gate)
        gate["MSM_PROVIDER_GENERATIONS"]["status"]="OPEN"
        check_exchange_base_identity(base,gate)

    def test_exact_source(self):
        r=check_contract()
        self.assertEqual(r["original_target_count"],12)
        self.assertEqual(r["target_count"],15)
        self.assertEqual(r["ablation_count"],120)
    def test_distinct_goals(self):
        self.assertEqual(len(targets("canary")),3)
        self.assertEqual(len(set(x["id"] for x in targets())),15)
        self.assertEqual(len(read("TARGETS.json")["mandatory_s1"]),5)
    def test_union_not_sum(self):
        rows=[{"name":"a","overlap":2},{"name":"b","overlap":1}]
        for policy in ("MARGINAL_COST","DIVERSE_INTERFACE","PRESSURE_POINT"):
            picked,used=choose_union(rows,{"a":{"x","y"},"b":{"y","z"}},{"x"},3,policy)
            self.assertEqual(set(picked),{"a","b"})
            self.assertEqual(used,{"x","y","z"})
    def test_floor_and_cap(self):
        with self.assertRaises(ValueError):choose_union([],{},{"a"},0,"MARGINAL_COST")
        picked,used=choose_union([{"name":"a"}],{"a":{"x"}},set(),0,"MARGINAL_COST")
        self.assertEqual(picked,[])
        self.assertEqual(used,set())
    def test_benchmark_denominator(self):
        keys=trial_keys()
        self.assertEqual(len(keys),288)
        self.assertEqual(len(set(keys)),288)
    def test_original_optional(self):
        self.assertFalse(read("BUILD_CONTRACT.json")["original_direct_required"])
        self.assertEqual(len(read("ACCEPTANCE.json")["required"]),13)

    def test_receipt_pin_successor(self):
        old=load(BASE/"RECEIPTS.json");new=effective_catalog(old)
        self.assertEqual(len(old["artifacts"]),len(new["artifacts"]))
        self.assertEqual(len(CORRECTIONS),5)
        for a,b in zip(old["artifacts"],new["artifacts"]):
            if a["id"] in CORRECTIONS:
                self.assertEqual(a["tree"],BAD_TREE)
                self.assertEqual(b,{**a,"tree":ACTUAL_TREE})
            else:self.assertEqual(a,b)
        bad=copy.deepcopy(old)
        next(a for a in bad["artifacts"] if a["id"] in CORRECTIONS)["tree"]="0"*40
        with self.assertRaises(ValueError):effective_catalog(bad)
    def test_named_hygiene_scope(self):
        module="R8Provider_"+"a"*32
        def name(parts):
            out=["anonymous"]
            for x in parts:out=["num" if isinstance(x,int) else "str",out,x]
            return out
        parts=["a","_@","_internal",0,module,2313463286,"_hygCtx","_hyg",54]
        e={"format":"LEAN_EXPR_DAG_V1","nodes":[["lam",name(parts),"1","2","default"],
                    ["const",name(parts),[]],["lam",name([module]),"1","2","default"]]}
        result=original_expression(e,module)
        expected=copy.deepcopy(e);parts[4]="OpicaAttempt";expected["nodes"][0][1]=name(parts)
        self.assertEqual(result,expected)
        self.assertNotEqual(e,result)
        self.assertEqual(result["nodes"][1:],e["nodes"][1:])
    def test_bounded_dispositions(self):
        row={"status":"NO_QUALIFIED_PROOF_BOUNDED","planned_candidates":1,
             "attempts":[{"candidate":{"id":"a"},"status":"REJECTED_SCOPED_APPLICATION"}],
             "bounded_menu_complete":True}
        self.assertTrue(complete_search(row))
        self.assertFalse(complete_search({**row,"bounded_menu_complete":False}))
        self.assertFalse(complete_search({**row,"planned_candidates":2}))
        self.assertFalse(complete_search({**row,"attempts":[{"candidate":{"id":"a"},"status":"BLOCKED_OR_REJECTED"}]}))
        self.assertFalse(complete_search({**row,"missing_prerequisites":["unproved"]}))
    def test_qualification_schedule_separates_caps(self):
        plan={"frozen":{"prerequisite_receipts":{},"ablation":None},
              "freeze_sha256":"a"*64,"candidates":[{"action_id":str(i),"term_plan":{"i":i}} for i in range(7)]}
        schedule=qualification_schedule(plan)
        self.assertEqual(len(schedule["scheduled"]),4)
        self.assertEqual(schedule["not_scheduled"],["4","5","6"])
        row={"status":"NO_QUALIFIED_PROOF_BOUNDED","planned_candidates":4,
             "attempts":[{"candidate":x,"status":"REJECTED_SCOPED_APPLICATION"} for x in schedule["scheduled"]],
             "qualification_schedule":schedule,"freeze_sha256":plan["freeze_sha256"],"bounded_menu_complete":True}
        self.assertTrue(complete_search(row))
        self.assertFalse(complete_search({**row,"bounded_menu_complete":False}))
        self.assertFalse(complete_search({**row,"attempts":row["attempts"][:-1]}))
        wrong=copy.deepcopy(row);wrong["attempts"][0]["status"]="DEFERRED_CONFIGURED_BUDGET"
        self.assertFalse(complete_search(wrong))
        wrong=copy.deepcopy(row);wrong["attempts"][0]["candidate"]={"id":"replacement"}
        self.assertFalse(complete_search(wrong))
    def test_compatibility_overlay_preserves_exact_source_preimages(self):
        from ..opica_round7_unified_compression.stage_overlay import POLICY,V2_POLICY,LEGACY_POLICY,replacement,blob,policy
        from ..opica_round7_unified_compression.common import REPO
        p=policy();old=load(LEGACY_POLICY);v2=load(V2_POLICY)
        self.assertEqual(p["parent_blob"],blob(V2_POLICY.read_bytes()))
        self.assertEqual(v2["parent_blob"],blob(LEGACY_POLICY.read_bytes()))
        self.assertEqual(p["rows"][:9],v2["rows"])
        self.assertEqual(v2["rows"][:len(old["rows"])],old["rows"])
        self.assertEqual(len(p["rows"]),12)
        for row in p["rows"]:
            raw=(REPO/row["path"]).read_bytes()
            self.assertEqual(blob(raw),row["before"])
            self.assertEqual(blob(replacement(raw,row)),row["after"])
            self.assertNotEqual(row["before"],row["after"])
    def test_v3_scope_rejects_protected_changes(self):
        from ..documentation_combined import round7_minimum_sufficient_scope_v3 as scope
        regular=lambda v:("100644","blob",v*40)
        authored={"math.lean":regular("1"),"generated.json":regular("2"),"repair.py":regular("3")}
        current={**authored,scope.SELF:regular("4"),scope.POLICY:regular("5")}
        self.assertEqual(scope.check_tree(authored,current,{"generated.json"}),set())
        self.assertEqual(scope.check_tree(authored,{**current,"generated.json":regular("6")},{"generated.json"}),{"generated.json"})
        with self.assertRaises(ValueError):scope.check_tree(authored,{**current,"math.lean":regular("6")},{"generated.json"})
        with self.assertRaises(ValueError):scope.check_tree(authored,{k:v for k,v in current.items() if k!=scope.POLICY},{"generated.json"})
    def test_conditional_parent_reconciliation(self):
        from .execution_context_v4 import conditional_record,reconcile_conditions,accounted,CONDITIONAL,provider_context,verify_context
        parent={"id":"p","prerequisites":[]};child={"id":"c","prerequisites":["p"]}
        negative={"id":"p","target":parent,"status":"NO_MATCH_BOUNDED","planned_candidates":0,
                  "attempts":[],"bounded_menu_complete":True}
        from ..opica_round7_unified_compression.common import digest
        context=provider_context([])
        conditional={"id":"c","target":child,"status":CONDITIONAL,"conditional":conditional_record(child,[]),
                     "provider_context":context,"provider_context_sha256":digest(context),"execution_disposition":"CONDITIONAL_NOT_EXECUTED"}
        self.assertTrue(verify_context(conditional,child,[]))
        expected={"p":parent,"c":child}
        self.assertTrue(accounted(reconcile_conditions({"p":negative,"c":conditional},expected)["c"]))
        self.assertFalse(accounted(reconcile_conditions({"c":conditional},expected)["c"]))
        self.assertFalse(accounted(reconcile_conditions({"p":{**negative,"bounded_menu_complete":False},"c":conditional},expected)["c"]))
        with self.assertRaises(ValueError):verify_context({**conditional,"qualified":True},child,[])
    def test_checkpoint_rejects_other_attempt_and_context(self):
        from .checkpoint_v4 import identity_for,begin,validate
        plan={"frozen":{"epoch":{"head":"a","run":"1","attempt":"2"}},"freeze_sha256":"a"*64}
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);row=begin(root,plan,{"scheduled":[]},[])
            self.assertEqual(validate(root,row),root.resolve())
            with self.assertRaises(ValueError):validate(root,{**row,"provider_context_sha256":"other"})
            with self.assertRaises(ValueError):validate(root,{**row,"epoch":{"head":"a","run":"1","attempt":"3"}})
    def test_cross_attempt_semantic_identity(self):
        from .checkpoint_v8 import compatible
        import copy
        epoch={"head":"h","tree":"t","compiler":"4.35.0","package_lock_sha256":"a","effective_source_digest":"b",
               "definition_sha256":"c","policy_sha256":"d","run":"1","attempt":"1","msm_scope":"research"}
        plan={"status":"FROZEN","frozen":{"epoch":epoch,"target":{"allowed_constants":{"old":"A"}},
               "constant_table":[{"id":"old","declaration":"A","module":"M","role":"constant"}],"prerequisite_receipts":{}}}
        new=copy.deepcopy(plan);new["frozen"]["epoch"]["attempt"]="2"
        new["frozen"]["target"]["allowed_constants"]={"new":"A"};new["frozen"]["constant_table"][0]["id"]="new"
        self.assertTrue(compatible(plan,new))
        for key in ("tree","compiler","definition_sha256","policy_sha256","run"):
            bad=copy.deepcopy(new);bad["frozen"]["epoch"][key]="changed"
            self.assertFalse(compatible(plan,bad))
        bad=copy.deepcopy(new);bad["frozen"]["prerequisite_receipts"]={"parent":"receipt"}
        self.assertFalse(compatible(plan,bad))
        self.assertFalse(compatible(plan,plan))
    def test_incomplete_implementation_cannot_authorize_long_run(self):
        from .launch import implementation_blockers
        blockers=implementation_blockers()
        self.assertEqual({x["id"] for x in blockers if x["kind"]=="MISSING_HISTORICAL_TARGET"},
                         set())
        self.assertEqual(len([x for x in blockers if x["kind"]=="MISSING_BENCHMARK_EXECUTION_ADAPTER"]),3)
        self.assertTrue(blockers)
    def test_atomic_provider_wave(self):
        from .execution_context_v4 import admit_wave
        def provider(name,generation,parents):
            return {"declaration":name,"target":name,"generation":generation,"parents":parents,
                    "receipt_sha256":"a"*64,"status":"QUALIFIED_MATERIALIZED"}
        a=provider("A",1,[]);b=provider("B",2,["A"]);c=provider("C",2,["B"])
        self.assertEqual(len(admit_wave([a],[b])),2)
        for new in ([b,c],[b,b],[provider("A",2,[])],[provider("D",3,["A"])]):
            with self.assertRaises(ValueError):admit_wave([a],new)
    def test_source_control_ledger_does_not_promote_finite_fixture(self):
        from .falsification_v8 import ledger
        r=ledger([],[],None)
        self.assertFalse(r["full_source_matched_control_acceptance"])
        self.assertTrue(any(x["fixture_replayed"] for x in r["records"]))
        self.assertTrue(any(not x["fixture_replayed"] for x in r["records"]))
    def test_exact_falsification_preflight(self):
        from .falsification_v5 import controls
        rows=controls()
        self.assertEqual(len(rows),9)
        self.assertEqual(len({x["id"] for x in rows}),9)
        self.assertTrue(all(x["status"]=="PASS_EXACT_FINITE_CONTROL" and not x["actual_zeta_counterexample"] for x in rows))
    def test_sharded_corpus_transport(self):
        from ..opica_round7_unified_compression.common import sha
        import hashlib
        data=b"{}"
        index={"schema":"OPICA_MSM_CORPUS_SHARD_INDEX_V1","approval":APPROVAL,
               "packet_manifest_sha256":hashlib.sha256(data).hexdigest(),
               "shards":[{"artifact_id":11,"archive_sha256":"a"*64},{"artifact_id":12,"archive_sha256":"b"*64}]}
        def fetch(part,artifact,expected):
            source=part/"packet";source.mkdir(parents=True)
            (source/("manifest.json" if artifact==11 else "member.txt")).write_bytes(data)
            return source,{"artifact_id":artifact,"archive_sha256":expected,"approval":APPROVAL}
        with tempfile.TemporaryDirectory() as d:
            packet,receipts=assemble_shards(Path(d),index,10,fetch)
            self.assertEqual(len(receipts),2);self.assertEqual(sha(packet/"manifest.json"),index["packet_manifest_sha256"])
        with tempfile.TemporaryDirectory() as d:
            bad={**index,"shards":[index["shards"][0],index["shards"][0]]}
            with self.assertRaises(ValueError):assemble_shards(Path(d),bad,10,fetch)
        with tempfile.TemporaryDirectory() as d:
            bad={**index,"packet_manifest_sha256":"0"*64}
            with self.assertRaises(ValueError):assemble_shards(Path(d),bad,10,fetch)
    def test_corpus_path_escape(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);(root/"file").write_text("data")
            self.assertEqual(checked_path(root,"file",set()),root/"file")
            for p in ("../file","/file","./file","dir\\\\file"):
                with self.assertRaises(ValueError):checked_path(root,p,set())
            with self.assertRaises(ValueError):checked_path(root,"file",{"file"})

    def test_benchmark_partition_and_trial_binding(self):
        from .benchmark import trial_request,trial_binding,verify_partition,TRIAL_FIELDS
        from ..opica_round7_unified_compression.common import sha,write
        from .policy import OPEN
        e={"msm_scope":"research","head":"a","attempt":"1"}
        p=read("BENCHMARK_POLICY.json");tid=(p["calibration"]+p["held_out"])[0]
        key={"target":tid,"system":"MSM","cache":"COLD","rep":1}
        records=[dict(zip(TRIAL_FIELDS,k)) for k in trial_keys() if k[:2]==(tid,"MSM")]
        part={"schema":"OPICA_MSM_BENCHMARK_PARTITION_V2","epoch":e,"index":0,
              "system":"MSM","records":records,"claims":OPEN}
        verify_partition(part,e)
        pair={**part,"schema":"OPICA_MSM_BENCHMARK_PAIR_V3","rep":1,"records":[r for r in records if r["rep"]==1]}
        verify_partition(pair,e)
        with self.assertRaises(ValueError):verify_partition({**pair,"rep":2},e)
        with self.assertRaises(ValueError):verify_partition({**pair,"records":records},e)
        for bad in ({**part,"records":records[:-1]}, {**part,"records":records[:-1]+records[:1]},
                    {**part,"index":1}, {**part,"epoch":{**e,"attempt":"2"}}):
            with self.assertRaises(ValueError):verify_partition(bad,e)
        with self.assertRaises(ValueError):trial_request(e,{**key,"rep":True})
        with tempfile.TemporaryDirectory() as d:
            root=Path(d)
            def fixture(k,prior=None):
                w=root/(str(k["rep"])+"-"+k["cache"]);(w/"trial").mkdir(parents=True)
                req=trial_request(e,k);write(w/"TRIAL_REQUEST.json",req)
                row={"id":req["target"]["id"],"target":req["target"],"scope":"research",
                     "status":"BLOCKED","claims":OPEN}
                write(w/"trial/TARGET_RESULT.json",row)
                resource={"schema":"OPICA_MSM_TRIAL_RESOURCE_V3","trial_key":k,
                          "request_sha256":sha(w/"TRIAL_REQUEST.json"),
                          "result_sha256":sha(w/"trial/TARGET_RESULT.json"),"target":row["id"],
                          "build_present_before":k["cache"]=="WARM","build_present_after":True,
                          "cold_predecessor_sha256":prior}
                write(w/"TRIAL_RESOURCE.json",resource)
                return w,row,resource
            cold,row,c=fixture(key)
            self.assertEqual(trial_binding(cold,row,e,key),c)
            for bad in ({**key,"rep":2},{**key,"system":next(x for x in p["reference_systems"] if x!="MSM")},
                        {**key,"cache":"WARM"}):
                with self.assertRaises(ValueError):trial_binding(cold,row,e,bad)
            with self.assertRaises(ValueError):trial_binding(cold,row,{**e,"attempt":"2"},key)
            warmkey={**key,"cache":"WARM"}
            warm,row,w=fixture(warmkey,sha(cold/"TRIAL_RESOURCE.json"))
            self.assertEqual(trial_binding(warm,row,e,warmkey),w)
            write(warm/"trial/FROZEN_PLAN.json",{"frozen":{"epoch":{**e,"attempt":"2"},"target_policy":row["target"]}})
            with self.assertRaises(ValueError):trial_binding(warm,row,e,warmkey)
            (warm/"trial/FROZEN_PLAN.json").unlink()
            (cold/"TRIAL_RESOURCE.json").unlink()
            write(cold/"TRIAL_RESOURCE.json",{**c,"build_present_after":False})
            with self.assertRaises(ValueError):trial_binding(warm,row,e,warmkey)

if __name__=="__main__":unittest.main()
