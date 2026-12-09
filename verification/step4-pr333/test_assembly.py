"""Fast source and diagnostic checks for the Step 4 assembly matrix."""
import re
import unittest

from qualify_assembly import BASE, GROUPS, HYBRID, configuration
from qualify_paper import check_closure_markers
from s3_direct import git


class AssemblyChecks(unittest.TestCase):
    def test_longer_terminal_names_do_not_count_as_their_prefix(self):
        names = ["Demo.terminal", "Demo.terminal_isotypic", "Demo.terminal_retained"]
        lines = ["info: PAPER_CHECKED_CLOSURE " + name for name in names]
        check_closure_markers("\n".join(lines), names)
        for malformed in [lines[1:], lines + lines[:1], lines + ["PAPER_CHECKED_CLOSURE Demo.unexpected"]]:
            with self.assertRaises(ValueError):
                check_closure_markers("\n".join(malformed), names)

    def test_roots_and_frozen_source_modules(self):
        seen = set()
        for group in GROUPS:
            modules, endpoints, cuts = configuration(group)
            roots = {root for names in modules.values() for root in names}
            self.assertTrue(seen.isdisjoint(roots), group)
            seen.update(roots)
            self.assertEqual(len(endpoints), len({alias for alias, *_ in endpoints}))
            self.assertTrue({root for _, root, _, _ in endpoints} <= roots)
            self.assertTrue({root for root, _, _ in cuts} <= roots)
            for module, names in modules.items():
                source = git("show", "HEAD:" + module.replace(".", "/") + ".lean").decode()
                for name in names:
                    short = re.escape(name.rsplit(".", 1)[-1])
                    self.assertRegex(source, rf"(?m)^(?:theorem|lemma)\s+(?:[\w']+\.)*{short}\b", name)
            for _, _, _, references in endpoints:
                for module in references:
                    path = module.replace(".", "/") + ".lean"
                    self.assertEqual(git("show", f"{BASE}:{path}"), git("show", f"HEAD:{path}"), path)
        self.assertTrue(set(HYBRID.values()) <= seen)


if __name__ == "__main__":
    unittest.main()
