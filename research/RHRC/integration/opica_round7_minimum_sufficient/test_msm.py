import unittest
from .policy import check_contract,read,targets
from .freeze import choose_union
from .benchmark import trial_keys

class MSMContracts(unittest.TestCase):
    def test_exact_source(self):
        r=check_contract()
        self.assertEqual(r["target_count"],12)
        self.assertEqual(r["ablation_count"],120)
    def test_distinct_goals(self):
        self.assertEqual(len(targets("canary")),3)
        self.assertEqual(len(set(x["id"] for x in targets())),12)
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

if __name__=="__main__":unittest.main()
