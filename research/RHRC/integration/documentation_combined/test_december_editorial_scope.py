import unittest
from . import december_editorial_scope as scope

class EditorialScopeTests(unittest.TestCase):
    def setUp(self):
        r = scope.REGULAR
        self.authored = {scope.SELF: (*r,"a"*40), "archive.pdf": (*r,"b"*40),
                         "proof.lean": (*r,"c"*40), "canonical.json": (*r,"d"*40),
                         "protected.json": (*r,"e"*40)}
        self.current = {**self.authored, scope.POLICY: (*r,"f"*40), scope.SELF:(*r,"1"*40)}
        self.active = {"canonical.json","protected.json"}
        self.protected = {"protected.json"}
        self.digest = "2"*64
        self.template = ('POLICY_SHA256 = "'+"0"*64+'"\n').encode()
        self.validator = self.template.replace(b"0"*64,b"2"*64)

    def verify(self, current):
        return scope.classify(self.authored,current,self.active,self.protected,
                              self.template,self.validator,self.digest)

    def test_exact_and_generated_only(self):
        self.assertEqual(self.verify(self.current),[])
        x = dict(self.current); x["canonical.json"] = (*scope.REGULAR,"3"*40)
        self.assertEqual(self.verify(x),["canonical.json"])

    def test_refuse_mutation(self):
        for path in ("archive.pdf","proof.lean","protected.json"):
            x=dict(self.current); x[path]=(*scope.REGULAR,"3"*40)
            with self.assertRaises(ValueError): self.verify(x)
        for path in (scope.POLICY,"archive.pdf"):
            x=dict(self.current); del x[path]
            with self.assertRaises(ValueError): self.verify(x)
        x=dict(self.current); x["unreviewed.md"]=(*scope.REGULAR,"3"*40)
        with self.assertRaises(ValueError): self.verify(x)

    def test_refuse_unsealed_validator(self):
        with self.assertRaises(ValueError):
            scope.classify(self.authored,self.current,self.active,self.protected,
                           self.template,self.template,self.digest)

if __name__ == "__main__":
    unittest.main()
