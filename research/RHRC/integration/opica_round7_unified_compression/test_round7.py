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

if __name__=="__main__":unittest.main()
