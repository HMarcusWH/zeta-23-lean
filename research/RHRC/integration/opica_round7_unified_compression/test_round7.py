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

if __name__=="__main__":unittest.main()
