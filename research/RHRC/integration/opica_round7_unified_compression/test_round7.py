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
        target=TargetSpec("fixture","Test.goal","Zeta23.Example","0"*64,{"a":"Test.fact"},
             sorted(["propext","Classical.choice","Quot.sound"]),["Zeta23.Example"],
             list(PER_ATTEMPT_GATES),"type",["Test.goal"])
        frozen={"target":target.to_dict(),"expected_expression":{}}
        with self.assertRaisesRegex(ValueError,"escaped"):
            next_menu(frozen,SimpleNamespace(statements=[]),GrammarProfile([],[]),SearchBudget(),{"x"},{},set(),0)

if __name__=="__main__":unittest.main()
