"""Adversarial tests for the exact sealed Round 7 successor."""
import unittest
from . import round7_scope_v2 as scope

class Round7LaunchScopeControls(unittest.TestCase):
    def test_exact_successor_and_generated_allowance(self):
        base={"math.lean":("100644","blob","1"*40),
              "generated.json":("100644","blob","2"*40),
              "frozen.json":("100644","blob","3"*40)}
        regular=lambda v:("100644","blob",v*40)
        authored={**base,"research.py":regular("4")}
        current={**authored,scope.SELF:regular("5"),scope.POLICY:regular("6")}
        scope.check_tree(authored,current,{"generated.json"})
        scope.check_tree(authored,{**current,"generated.json":regular("7")},{"generated.json"})
        for name in ("math.lean","frozen.json","research.py"):
            with self.subTest(name=name),self.assertRaises(ValueError):
                scope.check_tree(authored,{**current,name:regular("9")},{"generated.json"})
        for name in (scope.POLICY,scope.SELF,"math.lean"):
            with self.subTest(name=name),self.assertRaises(ValueError):
                scope.check_tree(authored,{k:v for k,v in current.items() if k!=name},{"generated.json"})
        with self.assertRaises(ValueError):
            scope.check_tree(authored,{**current,"unexpected.lean":regular("8")},{"generated.json"})
        with self.assertRaises(ValueError):
            scope.check_tree(authored,{**current,"generated.json":("100755","blob","7"*40)},{"generated.json"})

if __name__=="__main__":unittest.main()
