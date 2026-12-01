"""Portable positive and negative controls; no synthetic theorem authority."""
import tempfile
from pathlib import Path
import unittest
import zipfile
from .common import canonical,loads,validate_edges,write
from .dependency_graph import Graph
from .receipt_intake import safe_zip
from .campaign import write_set

def row(name,module="Zeta23.Example",kind="THEOREM",types=(),values=(),structural=(),complete=True):
    return {"name":name,"module":module,"kind":kind,"public":True,"value_complete":complete,
            "type_refs":sorted(types),"value_refs":sorted(values),"structural_refs":sorted(structural)}

class GraphControls(unittest.TestCase):
    def setUp(self):
        tmp=tempfile.TemporaryDirectory();self.addCleanup(tmp.cleanup)
        self.root=Path(tmp.name);self.graph=Graph(self.root/"graph.sqlite");self.addCleanup(self.graph.db.close)
    def add(self,rows,name="edges.jsonl"):
        p=self.root/name
        p.write_bytes(b"".join(canonical(r) for r in rows));self.graph.add_edges(p)
    def test_complete_channels_and_cycle(self):
        self.add([row("root",types=["type"],values=["donor"],structural=["rec","rec"]),
                  row("type"),row("donor","Zeta23Arithmetic.Example",values=["leaf"]),
                  row("rec",kind="RECURSOR",structural=["root","leaf"]),row("leaf")])
        self.assertEqual(self.graph.closure("root"),{"root","type","donor","rec","leaf"})
        self.assertEqual(self.graph.closure("root",("value_refs",)),{"root","donor","leaf"})
        self.assertEqual(self.graph.reverse({"leaf"}),{"root","donor","rec","leaf"})
        self.assertEqual(self.graph.coverage()["edges_by_channel"]["structural_refs"],4)
        self.assertEqual(self.graph.missing(),set())
    def test_incomplete_boundary_blocks_transitive_use(self):
        self.add([row("root",values=["alias"]),row("alias",values=["missing"]),row("good"),
                  row("bad","Zeta23Arithmetic.Test",kind="AXIOM"),row("badUser",values=["bad"])])
        self.assertEqual(self.graph.missing(),{"missing"})
        self.assertEqual(self.graph.excluded(),{"missing","alias","root","bad","badUser"})
    def test_same_epoch_conflict_and_exact_duplicate(self):
        self.add([row("x")]);self.add([row("x")],"dup")
        self.assertEqual(self.graph.coverage()["declarations"],1)
        with self.assertRaisesRegex(ValueError,"conflicting"):
            self.add([row("x","Zeta23Arithmetic.Test")],"conflict")
    def test_rec_rule_and_value_mutations(self):
        with self.assertRaisesRegex(ValueError,"duplicate expression"):
            validate_edges(row("r",values=["v","v"]))
        validate_edges(row("r",kind="RECURSOR",structural=["v","v"]))
        with self.assertRaisesRegex(ValueError,"duplicate JSON"):
            loads('{"name":"a","name":"b"}')
    def test_shards_preserve_exact_memberships(self):
        manifest=write_set(self.root,"scope",{"b","a"})
        self.assertEqual(manifest[0]["count"],2)
        self.assertEqual((self.root/manifest[0]["path"]).read_bytes(),b'{"name":"a"}\n{"name":"b"}\n')
    def test_zip_path_escape(self):
        path=self.root/"bad.zip"
        with zipfile.ZipFile(path,"w") as z:z.writestr("../escape",b"x")
        with self.assertRaisesRegex(ValueError,"unsafe ZIP"):
            safe_zip(path,self.root/"unpack")
        self.assertFalse((self.root.parent/"escape").exists())

class TransportControls(unittest.TestCase):
    def test_journal_detects_tampering(self):
        from .journal_adapter import Journal,replay
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/"journal.jsonl";j=Journal(path)
            j.append("START",{"target":"a"});j.append("DONE",{"status":"OPEN"});j.close()
            self.assertEqual(replay(path)["events"],2)
            path.write_bytes(path.read_bytes().replace(b'"OPEN"',b'"PASS"'))
            with self.assertRaisesRegex(ValueError,"journal replay"):
                replay(path)
    def test_transport_rejects_changed_bytes(self):
        from .transport import seal,verify
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp);(path/"data").write_bytes(b"a");seal(path);verify(path)
            (path/"data").write_bytes(b"b")
            with self.assertRaisesRegex(ValueError,"transport mismatch"):
                verify(path)
    def test_mixed_compiler_membership_refused(self):
        from .research_controller import read_members
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);(root/"closure-0.jsonl").write_bytes(b'"a"\n"b"\n')
            self.assertEqual(read_members(root),{"a","b"})
            (root/"closure-1.jsonl").write_bytes(b'"b"\n')
            with self.assertRaisesRegex(ValueError,"unsorted or duplicate"):
                read_members(root)

class FeedbackControls(unittest.TestCase):
    def test_feedback_cannot_expand_allowlist(self):
        from .feedback import next_menu
        from ..opica_composition.contracts import TargetSpec,SearchBudget,GrammarProfile,PER_ATTEMPT_GATES
        from types import SimpleNamespace
        target=TargetSpec("fixture","Test.goal","Zeta23.Example","0"*64,{"a"*64:"Test.fact"},
             sorted(["propext","Classical.choice","Quot.sound"]),["Zeta23.Example"],
             list(PER_ATTEMPT_GATES),"type",["Test.goal"])
        frozen={"target":target.to_dict(),"expected_expression":{}}
        with self.assertRaisesRegex(ValueError,"escaped"):
            next_menu(frozen,SimpleNamespace(statements=[]),GrammarProfile([],[]),SearchBudget(),{"b"*64},{},set(),0)
        plans, receipt = next_menu(frozen,SimpleNamespace(statements=[]),GrammarProfile([],[]),
                                   SearchBudget(),{"a"*64},{},set(),0)
        self.assertEqual(plans,[])
        self.assertEqual(receipt["status"],"EMPTY_RESTRICTED_SUBMENU")

class HarvestControls(unittest.TestCase):
    def test_bounded_completion_is_not_release_acceptance(self):
        from .harvest import execution_disposition
        expected={"a","b"}
        actual={"a":{"outcomes":[{"target":"a","status":"NO_MATCH_IN_GRAMMAR"}]},
                "b":{"outcomes":[{"target":"b","status":"STOCK_REPLAY_COMPRESSED_CANDIDATE","candidate":"c"}]}}
        qualified=[{"target":"b","candidate":"c"}]
        self.assertEqual(execution_disposition(expected,actual,qualified)["disposition"],"COMPLETE_BOUNDED_EXECUTION")
        self.assertEqual(execution_disposition(expected,actual,[])["alternate_unqualified"],1)
        self.assertEqual(execution_disposition(expected,{"a":actual["a"]},[])["missing_lanes"],["b"])
        blocked={"a":actual["a"],"b":{"outcomes":[{"target":"b","status":"BLOCKED_TARGET_EXPORT"}]}}
        self.assertEqual(execution_disposition(expected,blocked,[])["disposition"],"PARTIAL_OR_BLOCKED_EXECUTION")
        unknown={"a":actual["a"],"b":{"outcomes":[{"target":"b","status":"NOT_A_REAL_RESULT"}]}}
        self.assertEqual(execution_disposition(expected,unknown,[])["disposition"],"PARTIAL_OR_BLOCKED_EXECUTION")
        mixed={"a":actual["b"],"b":actual["b"]}
        with self.assertRaisesRegex(ValueError,"outcome target"):
            execution_disposition(expected,mixed,qualified)

    def test_final_workflow_gate_rejects_partial_or_missing_receipts(self):
        from .harvest import bounded_gate, REQUIRED_UPSTREAM
        from .transport import seal
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)
            with self.assertRaises((ValueError,OSError)):
                bounded_gate(path)
            write(path/"CAMPAIGN_ACCEPTANCE.json",{"schema":"OPICA_R7_EXECUTION_DISPOSITION_V1",
                "disposition":"PARTIAL_OR_BLOCKED_EXECUTION","missing_lanes":["a"],
                "blocked_outcomes":1,"alternate_unqualified":0,"release_acceptance":"OPEN","RH":"OPEN"})
            write(path/"UPSTREAM_JOB_STATUS.json",{k:{"result":"success"} for k in REQUIRED_UPSTREAM})
            seal(path)
            with self.assertRaisesRegex(ValueError,"bounded execution incomplete"):
                bounded_gate(path)

class RepairScopeControls(unittest.TestCase):
    def test_v3_scope_is_exact_and_rejects_downgrade(self):
        from ..documentation_combined import round7_scope_v3 as scope
        regular=lambda n:("100644","blob",n*40)
        authored={"production.lean":regular("1"),"test.py":regular("2"),"generated.json":regular("3")}
        current={**authored,scope.SELF:regular("4"),scope.POLICY:regular("5")}
        scope.check_tree(authored,current,{"generated.json"})
        scope.check_tree(authored,{**current,"generated.json":regular("6")},{"generated.json"})
        for name in (scope.SELF,scope.POLICY,"production.lean"):
            with self.subTest(name=name),self.assertRaises(ValueError):
                scope.check_tree(authored,{k:v for k,v in current.items() if k!=name},{"generated.json"})
        with self.assertRaises(ValueError):
            scope.check_tree(authored,{**current,"test.py":regular("7")},{"generated.json"})


class OvernightControls(unittest.TestCase):
    def test_target_matrices_and_reopening_contract(self):
        from .common import HERE,REPO,load
        import re
        targets=[x["id"] for x in load(HERE/"TARGETS.json")["targets"]]
        budget=load(HERE/"SEARCH_BUDGETS.json")
        self.assertEqual(len(targets),len(set(targets)))
        self.assertEqual(len(targets),36)
        self.assertTrue(set(budget["frontier_targets"])<=set(targets))
        workflow=(REPO/".github/workflows/opica-round7-unified-compression.yml").read_text()
        matrices=[set(s.split(", ")) for s in re.findall(r"target: \[([^\n]+)\]",workflow)]
        self.assertIn(set(targets),matrices)
        self.assertIn(set(budget["frontier_targets"]),matrices)
        for route in load(HERE/"HISTORICAL_REOPENING.json")["routes"]:
            self.assertTrue(set(route["targets"])<=set(targets))
            if route["closure"]:self.assertIn(route["closure"],route["targets"])
    def test_first_donor_cut_stops_at_attributed_boundary(self):
        from .provenance import first_donor_edges
        from .recursive_provider import path_routes
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);graph=Graph(root/"g.sqlite")
            try:
                p=root/"edges.jsonl"
                p.write_bytes(b"".join(canonical(r) for r in [row("n",values=["a"]),row("a","Zeta23Arithmetic.Test",values=["b"]),row("b","Zeta23Arithmetic.Test"),row("u",values=["n"])]))
                graph.add_edges(p)
                self.assertEqual(first_donor_edges(graph,"u"),[{"from":"n","to":"a","channel":"value_refs"}])
                paths,_=path_routes(graph,"a",{"u"},3,3,set())
                self.assertIn(("a","n","u"),paths)
                denied,_=path_routes(graph,"a",{"u"},3,3,{"n"})
                self.assertEqual(denied,[])
            finally:graph.db.close()
    def test_checkpoint_epoch_and_inventory_rejected(self):
        from .checkpoint import continuation
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);write(root/"epoch.json",{"head":"old","attempt":"1"})
            write(root/"source-coverage.json",{"m":"one"})
            self.assertEqual(continuation(root,{"head":"old","attempt":"1"},{"m":"one"}),root.resolve())
            with self.assertRaisesRegex(ValueError,"epoch/run/attempt"):
                continuation(root,{"head":"old","attempt":"2"},{"m":"one"})
            with self.assertRaisesRegex(ValueError,"inventory"):
                continuation(root,{"head":"old","attempt":"1"},{"m":"two"})
    def test_v4_scope_preserves_protected_source(self):
        from ..documentation_combined import round7_scope_v4 as scope
        regular=lambda n:("100644","blob",n*40)
        authored={"production.lean":regular("1"),"generated.json":regular("2")}
        current={**authored,scope.SELF:regular("3"),scope.POLICY:regular("4")}
        scope.check_tree(authored,current,{"generated.json"})
        with self.assertRaises(ValueError):
            scope.check_tree(authored,{**current,"production.lean":regular("5")},{"generated.json"})
        with self.assertRaises(ValueError):
            scope.check_tree(authored,{k:v for k,v in current.items() if k!=scope.POLICY},{"generated.json"})


class CIHistoryControls(unittest.TestCase):
    def test_real_target_preflight_partition(self):
        from .target_preflight import selected_roots
        from .common import HERE,load
        wanted={(x["declaration"],x["module"]) for x in load(HERE/"ROOTS.json")["roots"]}
        actual=[(x["declaration"],x["module"]) for partition in ("arithmetic","native-0","native-1","native-2")
                for x in selected_roots(partition)]
        self.assertEqual(set(actual),wanted)
        self.assertEqual(len(actual),len(wanted))
    def test_nested_manifest_is_bound(self):
        from .transport import seal,verify
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);child=root/"child";child.mkdir()
            (child/"data").write_bytes(b"x")
            seal(child);seal(root);verify(root)
            (child/"TRANSPORT_MANIFEST.json").write_bytes(b"{}")
            with self.assertRaisesRegex(ValueError,"transport mismatch"):verify(root)
    def test_attempt_artifact_cannot_be_resealed_as_a_new_result(self):
        from .journal_adapter import Journal,replay,verify_execution
        from .transport import seal
        from .common import sha
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);artifact=root/"a-attempt-0000";artifact.mkdir()
            row={"target":"a","candidate":"x","status":"SCOPED_APPLICATION_REJECTED","artifact":artifact.name}
            write(artifact/"result.json",row)
            journal=Journal(root/"RESEARCH_JOURNAL.jsonl")
            journal.append("ATTEMPT_FINISHED",{"target":"a","candidate":"x","status":row["status"],"receipt":sha(artifact/"result.json")})
            journal.close()
            epoch={"head":"fixture"}
            record={"schema":"OPICA_R7_EXECUTION_V1","epoch":epoch,"lane":"a","outcomes":[row],"attempts":1,
                    "journal_replay":replay(root/"RESEARCH_JOURNAL.jsonl")}
            write(root/"EXECUTION_RESULTS.json",record);seal(root)
            self.assertEqual(verify_execution(root,epoch),record)
            (root/"TRANSPORT_MANIFEST.json").unlink()
            (artifact/"result.json").unlink()
            write(artifact/"result.json",{**row,"status":"STOCK_REPLAY_NO_COMPRESSION"});seal(root)
            with self.assertRaisesRegex(ValueError,"candidate receipt/journal mismatch"):verify_execution(root,epoch)
    def test_resource_reserve_is_not_extra_wall_time(self):
        import os,time
        from unittest.mock import patch
        from .resource_guard import remaining
        with patch.dict(os.environ,{"R7_JOB_DEADLINE_UNIX":str(time.time()+30),"R7_JOB_RESERVE_SECONDS":"900"}):
            self.assertEqual(remaining(1000),0)
    def test_oversized_log_row_rejected(self):
        from .compiler_export import bounded_log_lines
        from .common import MAX_ROW
        from io import BytesIO
        self.assertEqual(list(bounded_log_lines(BytesIO(b"ok\n"))),[b"ok\n"])
        with self.assertRaisesRegex(ValueError,"oversized compiler log row"):
            list(bounded_log_lines(BytesIO(b"x"*(MAX_ROW+64))))
    def test_v5_scope_preserves_protected_source(self):
        from ..documentation_combined import round7_scope_v5 as scope
        regular=lambda n:("100644","blob",n*40)
        authored={"production.lean":regular("1"),"generated.json":regular("2")}
        current={**authored,scope.SELF:regular("3"),scope.POLICY:regular("4")}
        scope.check_tree(authored,current,{"generated.json"})
        with self.assertRaises(ValueError):
            scope.check_tree(authored,{**current,"production.lean":regular("5")},{"generated.json"})


class GoalFirstControls(unittest.TestCase):
    def test_goal_directed_conjunction_uses_both_donors(self):
        from .retrieval import GoalFirst
        from ..opica_composition.composition_search import _Fact
        from ..opica_composition.contracts import SearchBudget
        from ..opica_composition.proposals import used_constant_ids
        c=lambda n:("const",n)
        ap=lambda f,x:("app",f,x)
        f=lambda mode,t,b:("forall",mode,t,b)
        prop=("sort",)
        P,Q=c("P"),c("Q")
        # And.intro's actual telescope shape; two donors are facts.
        intro=f("implicit",prop,f("implicit",prop,f("default",("bvar",1),
              f("default",("bvar",1),ap(ap(c("And"),("bvar",3)),("bvar",2))))))
        facts=[_Fact({"tag":"const","constant_id":h*64},c(n),t)
               for h,n,t in [("a","And.intro",intro),("b","donor1",P),("c","donor2",Q)]]
        s=GoalFirst(facts,SearchBudget(term_nodes=128,term_depth=12))
        result=next(s.solve(ap(ap(c("And"),P),Q),()),None)
        self.assertIsNotNone(result)
        self.assertEqual(used_constant_ids(result[0].plan),{"a"*64,"b"*64,"c"*64})
    def test_goal_first_does_not_invent_missing_donor(self):
        from .retrieval import GoalFirst
        from ..opica_composition.contracts import SearchBudget
        s=GoalFirst([],SearchBudget(term_nodes=32))
        self.assertEqual(list(s.solve(("const","unavailable"),())),[])
    def test_v6_scope_preserves_protected_source(self):
        from ..documentation_combined import round7_scope_v6 as scope
        regular=lambda n:("100644","blob",n*40)
        authored={"production.lean":regular("1"),"generated.json":regular("2")}
        current={**authored,scope.SELF:regular("3"),scope.POLICY:regular("4")}
        scope.check_tree(authored,current,{"generated.json"})
        with self.assertRaises(ValueError):
            scope.check_tree(authored,{**current,"production.lean":regular("5")},{"generated.json"})


class V7ReliabilityControls(unittest.TestCase):
    def test_marginal_cycles_and_shared_dependency(self):
        from .supplier_costs import propagate
        a={"x":["s","y"],"y":["x"],"z":["s"],"s":[],"w":["z"]}
        r=propagate(a,["x","w"],["x","w"])
        self.assertEqual(r["status"],"COMPLETE_SELECTED_MARGINALS")
        self.assertEqual(r["union_count"],5)
        self.assertEqual({x["name"]:(x["closure_count"],x["exclusive_among_all_direct_value_children"]) for x in r["measured"]},{"x":(3,2),"w":(3,2)})
    def test_transport_exact_utf8_row_limit(self):
        from .common import MAX_ROW
        from .transport import shard_rows
        with tempfile.TemporaryDirectory() as t:
            p=Path(t)
            self.assertEqual(shard_rows(p/"ok","x",["a"*(MAX_ROW-3)])[0]["bytes"],MAX_ROW)
            with self.assertRaises(ValueError):shard_rows(p/"bad","x",["a"*(MAX_ROW-2)])
            with self.assertRaises(ValueError):shard_rows(p/"utf8","x",["ä"*(MAX_ROW//2)])
    def test_overlay_preimage_and_output(self):
        from .stage_overlay import blob,replacement
        row={"path":"test.lean","before":blob(b"abc"),"after":blob(b"adc"),"replacements":[{"before":"b","after":"d"}]}
        self.assertEqual(replacement(b"abc",row),b"adc")
        with self.assertRaises(ValueError):replacement(b"abd",row)
        with self.assertRaises(ValueError):replacement(b"abc",{**row,"after":"0"*40})
    def test_v3_overlay_policy_rejects_parent_and_path_changes(self):
        from .stage_overlay import validate_policy,policy,load,POLICY,V2_POLICY,LEGACY_POLICY,blob
        import copy
        m=policy();v2=load(V2_POLICY);legacy=load(LEGACY_POLICY)
        def check(x):
            return validate_policy(x,v2,legacy,blob(V2_POLICY.read_bytes()),blob(LEGACY_POLICY.read_bytes()))
        self.assertEqual(len(check(m)["rows"]),12)
        for mutate in (
            lambda x:x.update(parent_blob="0"*40),
            lambda x:x["rows"][0].update(after="0"*40),
            lambda x:x["rows"][-1].update(path="Zeta23/Other.lean"),
            lambda x:x.update(mathlib_commit="0"*40)):
            bad=copy.deepcopy(m);mutate(bad)
            with self.assertRaises(ValueError):check(bad)
    def test_v3_overlay_exact_source_bytes(self):
        from .stage_overlay import policy,replacement,blob,REPO
        for row in policy()["rows"]:
            raw=(REPO/row["path"]).read_bytes()
            self.assertEqual(blob(replacement(raw,row)),row["after"])
    def test_proposition_partitions_are_exact(self):
        from .common import HERE,load
        doc=load(HERE/"TARGETS.json")
        modules=doc["proposition_modules"]
        self.assertEqual(len(modules),11)
        self.assertEqual({x["module"] for x in doc["targets"] if x.get("kind")=="value"},set(modules))
    def test_launch_rejects_wrong_attempt_and_source(self):
        from unittest.mock import patch
        from .launch_guard import authorized,REQUIRED,REPAIR
        ident={"head":"h","tree":"t"}
        from .gate_receipts import NAMES
        receipts={n:{"schema":"OPICA_R8_CANARY_RECEIPT_V1",**ident,"run":"1","attempt":"1","name":n,
                      "status":"PASS","evidence":{"fixture":"a"*64},"RH":"OPEN"} for n in NAMES}
        r={"schema":"OPICA_R8_CANARY_GATE_V1",**ident,"run":"1","attempt":"1","branch":REPAIR,
           "status":"PASS","jobs":{k:{"result":"success"} for k in REQUIRED},"receipts":receipts,"RH":"OPEN"}
        with patch("research.RHRC.integration.opica_round7_unified_compression.launch_guard.identity",return_value=ident):
            authorized(r,{"id":1,"run_attempt":1})
            with self.assertRaises(ValueError):authorized(r,{"id":1,"run_attempt":2})
            with self.assertRaises(ValueError):authorized({**r,"head":"old"},{"id":1,"run_attempt":1})
            with self.assertRaises(ValueError):authorized({**r,"status":"BLOCKED"},{"id":1,"run_attempt":1})


class V8ExecutionControls(unittest.TestCase):
    def test_projection_includes_structural_and_value_edges(self):
        from .graph_capsule import projected_fingerprint,make_projection
        from .transport import graph_fingerprint
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);g=Graph(root/"global.sqlite")
            try:
                path=root/"rows.jsonl";path.write_bytes(b"".join(canonical(r) for r in [
                    row("a",values=["b"],structural=["s"]),row("b",types=["t"]),row("s",values=["b"]),
                    row("t"),row("unrelated")]))
                g.add_edges(path);members=g.closure("a");sets=({"a"},members,set(),set())
                self.assertEqual(members,{"a","b","s","t"})
                expected=projected_fingerprint(g,sets)
                self.assertEqual(make_projection(g,root/"capsule.sqlite",sets),expected)
                small=Graph(root/"capsule.sqlite",existing=True)
                try:
                    self.assertEqual(graph_fingerprint(small),expected)
                    self.assertEqual(small.closure("a"),members)
                    self.assertIsNone(small.origin("unrelated"))
                    small.db.execute("DELETE FROM edge WHERE src='a' AND channel='structural_refs'")
                    self.assertNotEqual(graph_fingerprint(small),expected)
                finally:small.db.close()
            finally:g.db.close()
    def test_fair_qualification_queue_and_overflow(self):
        from .qualification_queue import schedule
        rows=[{"target":target,"candidate":str(i),"status":"STOCK_REPLAY_COMPRESSED_CANDIDATE",
             "closure":{"strict_reduction":True,"candidate_count":i+1}} for target in ("star-lower","proof-iv","a") for i in range(12)]
        planned,deferred,receipt=schedule(rows,9,4)
        self.assertEqual(len(planned),9);self.assertEqual(len(deferred),27)
        self.assertEqual(planned[0]["target"],"proof-iv")
        self.assertEqual(set(receipt["per_target"].values()),{3})
        with self.assertRaises(ValueError):schedule(rows+[rows[0]],9,4)
    def test_provider_inventory_rejects_forged_or_late_parent(self):
        from .provider_registry import provider_identity,verify_inventory
        from .common import digest
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);g=Graph(root/"g.sqlite")
            try:
                epoch={"head":"h","tree":"t","effective_source_digest":"e","generation":1}
                recipe={"epoch":{"head":"h","tree":"t","effective_source_digest":"e"},
                    "origin_target":"a","candidate":"b","freeze_sha256":"c","proof_expression_sha256":"d",
                    "type_sha256":"e","membership_sha256":digest(["leaf"])}
                pid=provider_identity(recipe);m="R8Provider_"+pid[:32];n=m+".result"
                path=root/"edges.jsonl";path.write_bytes(canonical(row(n,m,values=["leaf"]))+canonical(row("leaf")))
                g.add_edges(path)
                with g.db:
                    g.db.execute("INSERT INTO atlas VALUES(?,?,?,?)",(n,m,"e",canonical({"type_sha256":"e","axioms":[]})))
                r={"id":pid,"module":m,"declaration":n,"generation":1,"recipe":recipe,"status":"QUALIFIED_MATERIALIZED",
                    "type_sha256":"e","parents":[],"origin_target":"a"}
                verify_inventory(g,{**epoch,"provider_registry_sha256":digest([r])},[r])
                forged={**r,"parents":[n]}
                with self.assertRaises(ValueError):verify_inventory(g,{**epoch,"provider_registry_sha256":digest([forged])},[forged])
                forged={**r,"status":"STOCK_ONLY"}
                with self.assertRaises(ValueError):verify_inventory(g,{**epoch,"provider_registry_sha256":digest([forged])},[forged])
            finally:g.db.close()
    def test_attempt_ledger_rejects_incomplete_attempt(self):
        from .journal_adapter import Journal
        from .work_ledger import validate
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/"j.jsonl";epoch={"head":"h"}
            j=Journal(p);j.append("CAMPAIGN_LANE_STARTED",{"epoch":epoch,"lane":"a"})
            j.append("ATTEMPT_STARTED",{"target":"a","candidate":"c","freeze":"f"})
            j.append("LANE_HARVEST",{"attempts":1,"outcomes":0});j.close()
            with self.assertRaisesRegex(ValueError,"incomplete attempt ledger"):validate(p,epoch,"a")
    def test_prior_checkpoint_exact_source_and_archive(self):
        from .checkpoint_transport import stable_epoch,verify_authorization
        from .common import digest,sha
        from .transport import manifest
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);payload=root/"payload";payload.mkdir()
            (payload/"fixture").write_bytes(b"x");(root/"producer.zip").write_bytes(b"fixture")
            keys=("schema","head","tree","compiler","package_lock_sha256","effective_source_digest","exporter_sha256","codec_sha256","run")
            prior={k:k for k in keys};prior["attempt"]="1"
            current={**prior,"attempt":"2"}
            write(root/"CHECKPOINT_AUTHORIZATION.json",{"schema":"OPICA_R8_CHECKPOINT_TRANSPORT_V1",
                "status":"AUTHENTICATED_PRIOR_ATTEMPT","producer_epoch":prior,"head":prior["head"],"run":prior["run"],
                "consumer_attempt":"2","archive_sha256":sha(root/"producer.zip"),"expanded_inventory_sha256":digest(manifest(payload))})
            verify_authorization(payload,prior,current)
            with self.assertRaises(ValueError):verify_authorization(payload,prior,{**current,"compiler":"changed"})
            (payload/"fixture").write_bytes(b"mutated")
            with self.assertRaises(ValueError):verify_authorization(payload,prior,current)
    def test_alternate_merge_keeps_valid_group_without_recursion(self):
        from .alternate_merge import merge
        from .transport import seal,verify,seal_first_generation
        from .common import load
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);products=root/"products";products.mkdir()
            epoch={"head":"fixture"};write(products/"EPOCH_MANIFEST.json",epoch);write(products/"CAMPAIGN_RESULTS.json",[{"id":"a"}]);seal(products)
            inputs=root/"inputs";inputs.mkdir();group=inputs/"g0";group.mkdir()
            result={"target":"a","candidate":"c","status":"FIXTURE_ONLY"}
            write(group/"ALTERNATE_RESULTS.json",{"schema":"OPICA_R7_ALTERNATE_RESULTS_V1","RH":"OPEN",
                  "epoch":epoch,"group":0,"assigned_targets":["a"],"results":[result],"rejected_executions":[]})
            seal_first_generation(group);seal(group);merge(inputs,products,root/"merged");verify(root/"merged")
            self.assertEqual(load(root/"merged/ALTERNATE_RESULTS.json")["results"],[result])
            self.assertEqual(load(root/"merged/generations/RECURSIVE_GENERATIONS.json")["stopping_reason"],"PARTIAL_OR_BLOCKED_GENERATIONS")
    def test_exact_canary_denominator(self):
        from .gate_receipts import check,NAMES
        ident={"head":"h","tree":"t","run":"1","attempt":"1"}
        records={n:{"schema":"OPICA_R8_CANARY_RECEIPT_V1",**ident,"name":n,"status":"PASS","RH":"OPEN","evidence":{"fixture":"a"*64}} for n in NAMES}
        check(records,ident)
        with self.assertRaises(ValueError):check({k:v for k,v in records.items() if k!="pipeline-canary"},ident)
        with self.assertRaises(ValueError):check(records,{**ident,"attempt":"2"})
    def test_v8_contract_matches_actual_scope(self):
        from .common import HERE,load
        from .gate_receipts import NAMES
        c=load(HERE/"BUILD_CONTRACT.json")
        self.assertEqual(c["source_policy"],"ROUND7_COMPLETION_V10_SCOPE")
        self.assertEqual({"target-"+n for n in c["preflight"]["partitions"]}|{"native-preflight","archive-canary","pipeline-canary"},NAMES)
        self.assertEqual(len(load(HERE/"TARGETS.json")["targets"]),36)
        self.assertEqual(len(load(HERE/"ACCEPTANCE.json")["required"]),15)

class V9ReliabilityControls(unittest.TestCase):
    def test_v9_scope_preserves_protected_math_and_old_seals(self):
        from ..documentation_combined.round7_scope_v9 import check_tree,SELF,POLICY
        fixture={"old.lean":("100644","blob","a"),"legacy.json":("100644","blob","b")}
        final={**fixture,SELF:("100644","blob","c"),POLICY:("100644","blob","d")}
        self.assertEqual(check_tree(fixture,final,{"legacy.json"}),set())
        with self.assertRaises(ValueError):check_tree(fixture,{**final,"old.lean":("100644","blob","x")},{"legacy.json"})
        with self.assertRaises(ValueError):check_tree(fixture,{k:v for k,v in final.items() if k!=POLICY},{"legacy.json"})

    def test_strict_phase_identity_and_source_chain(self):
        from .receipt_intake import phase_receipt
        from .common import sha
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);spec={"kind":"strict-source","head":"h","tree":"t","run":1,"attempt":2}
            src={"schema":"STRICT_STEP4_STAGE_V1","head":"h","tree":"t","claim":"RH_OPEN"}
            write(root/"source.json",src);write(root/"r7-source.json",{"head":"old"})
            hashes={p.name:sha(p) for p in root.iterdir()}
            job={"schema":"STRICT_STEP4_JOB_V1","role":"source","head":"h","tree":"t",
                 "run":"1","attempt":"2","result":"PASS","files":hashes}
            path=root/"job.json";write(path,job)
            self.assertEqual(phase_receipt(root,spec)["source_chain"],hashes)
            for k,v in (("role","native"),("schema","COMPACT_WINDOW_JOB_V1"),("attempt","3"),("tree","other")):
                path.unlink();write(path,{**job,k:v})
                with self.assertRaisesRegex(ValueError,"job."+k):phase_receipt(root,spec)

    def test_first_generation_survives_corrupt_recursive_child(self):
        from .transport import seal,seal_first_generation,verify_first_generation,bind_recursive,verify_recursive,verify
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);write(root/"ALTERNATE_RESULTS.json",{"epoch":{"head":"h"},"group":0,"results":[]})
            write(root/"candidate-000/verdict.json",{"fixture":True})
            seal_first_generation(root);sub=root/"generations";sub.mkdir()
            write(sub/"RECURSIVE_GENERATIONS.json",{"epoch":{"head":"h"},"records":[]})
            seal(sub);bind_recursive(root);seal(root)
            verify_recursive(root)
            (sub/"RECURSIVE_GENERATIONS.json").write_text("{}")
            verify_first_generation(root)
            with self.assertRaises(ValueError):verify_recursive(root)
            with self.assertRaises(ValueError):verify(root)
            (root/"candidate-000/verdict.json").write_text("{}")
            with self.assertRaises(ValueError):verify_first_generation(root)

    def test_general_provider_partial_is_not_complete(self):
        from .research_products import general_complete
        self.assertTrue(general_complete({"stopping_reason":"NO_QUALIFIED_PROVIDERS","registry":[],"waves":[],
            "independent_assurance":{"status":"PASS_EXACT_GENERATION_RECONCILIATION","complete_population":True}}))
        self.assertFalse(general_complete({"stopping_reason":"NOT_RECEIVED"}))
        self.assertFalse(general_complete({"stopping_reason":"BOUNDED_GENERATIONS","waves":[{"status":"BOUNDED_PROVIDER_GENERATION_EXECUTED","rejected":[{"reason":"fixture"}]}]}))

    def test_capsule_requires_complete_candidate_population(self):
        from .pipeline_canary import compare_capsule_execution
        plan={"id":"t","freeze_sha256":"f","candidates":[{"action_id":x} for x in ("a","b")]}
        rows=[{"target":"t","candidate":x,"freeze_sha256":"f","status":"STOCK_REPLAY_NO_COMPRESSION",
               "closure":{"candidate_count":1},"plan":{"fixture":x}} for x in ("a","b")]
        a={"epoch":{"head":"h"},"lane":"t","attempts":2,"outcomes":rows,"input_scope":"FULL_GRAPH"}
        b={**a,"input_scope":"TARGET_CAPSULE"}
        self.assertEqual(compare_capsule_execution(a,b,plan)["attempted_candidates"],2)
        with self.assertRaises(ValueError):compare_capsule_execution(a,{**b,"attempts":1,"outcomes":rows[:1]},plan)
        with self.assertRaises(ValueError):compare_capsule_execution(a,{**b,"outcomes":[rows[0],{**rows[1],"closure":{"candidate_count":2}}]},plan)

class V10CompletionControls(unittest.TestCase):
    def test_v10_seal_rejects_protected_source_and_downgrade(self):
        from ..documentation_combined.round7_scope_v10 import check_tree,SELF,POLICY
        fixture={"old.lean":("100644","blob","a"),"legacy.json":("100644","blob","b")}
        final={**fixture,SELF:("100644","blob","c"),POLICY:("100644","blob","d")}
        self.assertEqual(check_tree(fixture,final,{"legacy.json"}),set())
        with self.assertRaises(ValueError):check_tree(fixture,{**final,"old.lean":("100644","blob","x")},{"legacy.json"})
        with self.assertRaises(ValueError):check_tree(fixture,{k:v for k,v in final.items() if k!=SELF},{"legacy.json"})

    def test_early_primary_deduplicate_exact_proofs_only(self):
        from .qualification_audit import combine
        def v(cid,proof):
            r={"target":"x","candidate":cid,"type_expression_sha256":"t","proof_expression_sha256":proof,
               "closure":{"candidate_membership_sha256":"m"}}
            return {"record":r,"receipt":{"verdict_sha256":cid}}
        primary={"records":[v("a","p")]}
        early={"records":[v("b","p"),v("c","q")]}
        result=combine(primary,early)
        self.assertEqual(len(result),2)
        self.assertEqual(len(result[0]["origins"]),2)

    def test_exact_optional_scope_and_mandatory_inventory(self):
        from .scope_contract import policy,validate_inventory,optional_module
        expected=policy()["excluded_modules"]
        inv={n:{"effective_sha256":None,"disposition":"EXCLUDED_SEPARATE_EPOCH"} for n in expected}
        inv["Zeta23Arithmetic.Fixture"]={"effective_sha256":"a","disposition":"EXACT"}
        self.assertEqual(validate_inventory(inv),sorted(expected))
        self.assertFalse(optional_module("Zeta23Arithmetic.Fixture"))
        self.assertTrue(optional_module("Development.Fixture"))
        inv["Zeta23Arithmetic.Fixture"]={"effective_sha256":None,"disposition":"UNEXPECTED_MISSING"}
        with self.assertRaises(ValueError):validate_inventory(inv)

    def test_durable_inventory_detects_path_escape_and_corruption(self):
        from .durable_archive import zip_inventory,object_record,path_for,store_root
        from .common import sha
        with tempfile.TemporaryDirectory() as tmp:
            root=store_root(Path(tmp))
            z=root/"a.zip"
            with zipfile.ZipFile(z,"w") as a:a.writestr("safe/log.txt","fixture")
            self.assertEqual(zip_inventory(z)["safe/log.txt"]["bytes"],7)
            h=sha(z);obj=path_for(root,h);z.rename(obj)
            object_record(root,obj,h)
            obj.write_bytes(b"corrupt")
            with self.assertRaises(ValueError):object_record(root,obj,h)
            with zipfile.ZipFile(z,"w") as a:a.writestr("../bad","fixture")
            with self.assertRaises(ValueError):zip_inventory(z)

    def test_review_refs_must_bind_actual_bytes(self):
        from .final_review import validate_evidence,exact_map
        index={"a":{"log":{"sha256":"b"}}}
        row={"disposition":"REVIEWED","analysis":"Fixture evidence comparison","evidence":[{"object_sha256":"a","member":"log","sha256":"b"}]}
        validate_evidence(row,index,{"REVIEWED"})
        with self.assertRaises(ValueError):validate_evidence({**row,"evidence":[]},index,{"REVIEWED"})
        with self.assertRaises(ValueError):validate_evidence({**row,"disposition":"PENDING"},index,{"REVIEWED"})
        with self.assertRaises(ValueError):validate_evidence({**row,"evidence":[{**row["evidence"][0],"sha256":"bad"}]},index,{"REVIEWED"})
        with self.assertRaises(ValueError):exact_map([{"id":"a"},{"id":"a"}],lambda r:r["id"])

    def test_pareto_keeps_distinct_arithmetic_cuts(self):
        from .cut_frontier import pareto
        def row(a,b,u):return {"candidate_populations":{"A_ATTRIBUTED_COMPACT":a},"expanded_candidate_count":b,"unresolved_count":u}
        a,b,c=row(2,5,0),row(1,7,0),row(3,8,1)
        self.assertEqual(pareto([a,b,c]),[a,b])

    def test_archive_denominator_has_early_and_primary(self):
        from .durable_archive import required_names
        names=required_names(7,2)
        self.assertIn("round7-early-qualified-0-7-2",names)
        self.assertIn("round7-execution-proof-iv-7-2",names)
        self.assertEqual(sum(x.startswith("round7-execution-") for x in names),36)

if __name__=="__main__":unittest.main()



