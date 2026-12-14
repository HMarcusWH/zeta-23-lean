"""Reject incomplete or mutated two-parent source compositions."""
import unittest
from . import step4_publication_scope as scope
from ..opica_composition.canonical import ContractError

def row(c):
    return ("100644","blob",c*40)

class CompositionTests(unittest.TestCase):
    def setUp(self):
        self.base = {"shared":row("a"),"conflict":row("b"),"protected":row("c")}
        self.step = {**self.base,"conflict":row("d"),"proof.lean":row("e")}
        self.pub = {**self.base,"conflict":row("f"),"paper.pdf":row("1")}
        self.resolutions = {"conflict":row("2")}
    def merge(self,step=None,pub=None,resolutions=None):
        return scope.merge_parent_trees(self.base,self.step if step is None else step,
            self.pub if pub is None else pub,self.resolutions if resolutions is None else resolutions,
            {"protected"})
    def test_exact_union(self):
        self.assertEqual(self.merge(),{**self.base,"conflict":row("2"),"proof.lean":row("e"),"paper.pdf":row("1")})
    def test_missing_extra_or_unresolved_conflict_rejected(self):
        for resolutions in ({},{"conflict":row("d")},{"conflict":row("2"),"shared":row("3")}):
            with self.subTest(resolutions=resolutions),self.assertRaises(ContractError):
                self.merge(resolutions=resolutions)
    def test_deleted_or_mutated_protected_path_rejected(self):
        for changed in ({p:v for p,v in self.step.items() if p!="shared"},
                        {**self.step,"protected":row("3")}):
            with self.assertRaises(ContractError):
                self.merge(step=changed)
    def test_generated_continuation_only(self):
        authored={**self.merge(),scope.SELF:row("4"),"generated":row("5")}
        digest="6"*64
        template=('POLICY_SHA256 = "'+"0"*64+'"\n').encode()
        validator=template.replace(b"0"*64,b"6"*64)
        current={**authored,scope.SELF:row("6"),scope.POLICY:row("7"),"generated":row("8")}
        def check(c):
            return scope.seal_continuation(authored,c,{"protected","generated"},{"protected"},template,validator,digest)
        self.assertEqual(check(current),["generated"])
        for path in ("protected","proof.lean","paper.pdf","other"):
            with self.subTest(path=path),self.assertRaises(ContractError):
                check({**current,path:row("9")})
        with self.assertRaises(ContractError):
            check({p:v for p,v in current.items() if p!="paper.pdf"})

if __name__ == "__main__":
    unittest.main()
