import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

from generate_order_witnesses import FORM_PLAN, groups


class OrderWitnessTests(unittest.TestCase):
    def test_every_source_constructor_has_a_plan(self):
        source = (ROOT / "syntax/solidityImportScript.sml").read_text()
        constructors = set()
        for datatype in ("src_expr", "src_stmt", "src_catch"):
            declaration = re.search(
                rf"^(?:Datatype:|;)\s*{datatype}\b(.*?)(?=^;|^End\b)",
                source,
                re.M | re.S,
            )
            self.assertIsNotNone(declaration)
            constructors.update(re.findall(r"^\s*[=|]\s*(Src\w+)", declaration[1], re.M))
        self.assertEqual(constructors, {form.constructor for form in FORM_PLAN})
        self.assertEqual(len(FORM_PLAN), len(constructors))

    def test_witness_families_exist_for_implemented_steps(self):
        names = {group.name for group in groups()}
        for form in FORM_PLAN:
            if form.step > 3:
                continue
            with self.subTest(constructor=form.constructor):
                self.assertTrue(form.families or form.reason)
                for family in form.families:
                    prefix = "witness_" + family
                    self.assertTrue(any(name == prefix or name.startswith(prefix + "_") for name in names),
                                    family)


if __name__ == "__main__":
    unittest.main()
