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
        r={"schema":"OPICA_R7_CANARY_GATE_V1",**ident,"run":"1","attempt":"1","branch":REPAIR,
           "status":"PASS","jobs":{k:{"result":"success"} for k in REQUIRED},"RH":"OPEN"}
        with patch("research.RHRC.integration.opica_round7_unified_compression.launch_guard.identity",return_value=ident):
            authorized(r,{"id":1,"run_attempt":1})
            with self.assertRaises(ValueError):authorized(r,{"id":1,"run_attempt":2})
            with self.assertRaises(ValueError):authorized({**r,"head":"old"},{"id":1,"run_attempt":1})
            with self.assertRaises(ValueError):authorized({**r,"status":"BLOCKED"},{"id":1,"run_attempt":1})

if __name__=="__main__":unittest.main()


