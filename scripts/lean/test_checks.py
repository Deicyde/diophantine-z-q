#!/usr/bin/env python3
"""Negative tests of scripts/lean/check_source.py and scripts/check_target.py on altered copies of the tree."""
import importlib.util
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


source = load(HERE / "check_source.py", "check_source")
target = load(ROOT / "scripts" / "check_target.py", "check_target")


class FrozenTarget(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp())
        for rel in (target.FROZEN, target.TARGET):
            (self.tmp / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / rel, self.tmp / rel)

    def tearDown(self):
        shutil.rmtree(self.tmp)

    def alter(self, rel, old, new):
        p = self.tmp / rel
        text = p.read_text(encoding="utf-8")
        self.assertIn(old, text)
        p.write_text(text.replace(old, new, 1), encoding="utf-8")

    def test_current_tree_passes(self):
        self.assertIsNone(target.check(ROOT))
        self.assertIsNone(target.check(self.tmp))

    def test_changed_frozen_file_is_rejected(self):
        p = self.tmp / target.FROZEN
        p.write_bytes(p.read_bytes() + b"\n")
        self.assertIsNotNone(target.check(self.tmp))

    def test_changed_statement_is_rejected(self):
        self.alter(target.TARGET, "∃ P : MvPolynomial (Fin 292890231905)", "∃ P : MvPolynomial (Fin 292890231906)")
        self.assertIsNotNone(target.check(self.tmp))

    def test_text_after_a_blank_line_is_rejected(self):
        p = self.tmp / target.TARGET
        text = p.read_text(encoding="utf-8")
        j = text.index("\n\n", text.index("∃ P : MvPolynomial"))
        p.write_text(text[:j] + "\n\n    ∨ True" + text[j:], encoding="utf-8")
        self.assertIsNotNone(target.check(self.tmp))


class Sources(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.base = Path(tempfile.mkdtemp())
        for d in ("src", "comparator"):
            shutil.copytree(ROOT / d, cls.base / d)

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.base)

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp())
        for d in ("src", "comparator"):
            shutil.copytree(self.base / d, self.tmp / d)

    def tearDown(self):
        shutil.rmtree(self.tmp)

    def run_check(self):
        paths = {"ROOT": self.tmp, "SRC": self.tmp / "src", "CMP": self.tmp / "comparator",
                 "S": self.tmp / "scripts" / "lean"}
        with mock.patch.multiple(source, **paths), mock.patch.object(sys, "argv", ["check_source.py"]), \
                mock.patch("builtins.print"):
            source.main()

    def append(self, rel, text):
        p = self.tmp / rel
        p.write_text(p.read_text(encoding="utf-8") + text, encoding="utf-8")

    def alter(self, rel, old, new):
        p = self.tmp / rel
        text = p.read_text(encoding="utf-8")
        self.assertIn(old, text)
        p.write_text(text.replace(old, new, 1), encoding="utf-8")

    def assertRejected(self):
        with self.assertRaises(SystemExit):
            self.run_check()

    def test_current_tree_passes(self):
        self.run_check()

    def test_theorem_in_a_challenge_is_rejected(self):
        self.append("comparator/Mazur.lean", "\ntheorem extra : True := trivial\n")
        self.assertRejected()

    def test_notation_in_a_challenge_is_rejected(self):
        self.append("comparator/Mazur.lean", "\nlocal notation \"always\" => True\n")
        self.assertRejected()

    def test_extended_target_is_rejected(self):
        p = self.tmp / "comparator" / "Mazur.lean"
        text = p.read_text(encoding="utf-8")
        line = "def target : Prop := ¬ MazurConjecture\n"
        self.assertIn(line, text)
        p.write_text(text.replace(line, line + "  ∨ True\n"), encoding="utf-8")
        self.assertRejected()

    def test_non_mathlib_import_in_a_challenge_is_rejected(self):
        p = self.tmp / "comparator" / "Hilbert10Q.lean"
        p.write_text("import ZInQKernel.Target\n" + p.read_text(encoding="utf-8"), encoding="utf-8")
        self.assertRejected()

    def test_module_outside_the_closure_is_rejected(self):
        (self.tmp / "src" / "Unused.lean").write_text("theorem unused : True := trivial\n", encoding="utf-8")
        self.assertRejected()

    def test_sorry_in_the_solution_is_rejected(self):
        self.append("comparator/solution.lean", "\ntheorem extra : False := sorry\n")
        self.assertRejected()

    def test_unexpected_file_in_src_is_rejected(self):
        (self.tmp / "src" / "notes.txt").write_text("notes\n", encoding="utf-8")
        self.assertRejected()

    # The reference statement of the unconditional Hilbert 10 theorem, its solution and the vendored proof.

    REFERENCE = "comparator/Hilbert10/Challenge.lean"

    def test_second_theorem_in_the_reference_is_rejected(self):
        self.append(self.REFERENCE, "\ntheorem extra : True := trivial\n")
        self.assertRejected()

    def test_second_sorry_in_the_reference_is_rejected(self):
        self.alter(self.REFERENCE, "def decodeCode (k : ℕ) : PolynomialCode :=\n",
                   "def decodeCode (k : ℕ) : PolynomialCode := sorry\ndef unused (k : ℕ) : PolynomialCode :=\n")
        self.assertRejected()

    def test_changed_theorem_in_the_reference_is_rejected(self):
        self.alter(self.REFERENCE, "theorem rationals_undecidable : ¬ ComputablePred RatCodeSolvable := by",
                   "theorem rationals_undecidable : ¬ ¬ ComputablePred RatCodeSolvable := by")
        self.assertRejected()

    def test_changed_definition_in_the_reference_is_rejected(self):
        self.alter(self.REFERENCE, "(decodePolynomial a.1 (decodeCode a.2)) = 0",
                   "(decodePolynomial a.1 (decodeCode a.2)) = 1")
        self.assertRejected()

    def test_changed_shared_definition_is_rejected(self):
        self.alter("comparator/Hilbert10Q.lean", "  if h : k < n then X ⟨k, h⟩ else 0",
                   "  if h : k < n then X ⟨k, h⟩ else 1")
        self.assertRejected()

    def test_extra_definition_in_the_reference_is_rejected(self):
        self.alter(self.REFERENCE, "theorem rationals_undecidable",
                   "def Unused : Prop := True\n\ntheorem rationals_undecidable")
        self.assertRejected()

    def test_instance_in_the_reference_is_rejected(self):
        self.alter(self.REFERENCE, "theorem rationals_undecidable",
                   "instance : Inhabited PolynomialCode := ⟨[]⟩\n\ntheorem rationals_undecidable")
        self.assertRejected()

    def test_non_mathlib_import_in_the_reference_is_rejected(self):
        p = self.tmp / self.REFERENCE
        p.write_text("import Hilbert10Q\n" + p.read_text(encoding="utf-8"), encoding="utf-8")
        self.assertRejected()

    def test_solution_importing_the_reference_is_rejected(self):
        p = self.tmp / "comparator" / "Hilbert10" / "Solution.lean"
        p.write_text("import Hilbert10.Challenge\n" + p.read_text(encoding="utf-8"), encoding="utf-8")
        self.assertRejected()

    def test_sorry_in_the_unconditional_solution_is_rejected(self):
        self.append("comparator/Hilbert10/Solution.lean", "\ntheorem extra : False := sorry\n")
        self.assertRejected()

    def test_axiom_in_the_vendored_proof_is_rejected(self):
        self.append("src/ZInQKernel/Contrib/Hilbert10/Endpoints.lean", "\naxiom extra : False\n")
        self.assertRejected()

    def test_extra_file_in_comparator_is_rejected(self):
        (self.tmp / "comparator" / "Hilbert10" / "Extra.lean").write_text("theorem extra : True := trivial\n",
                                                                          encoding="utf-8")
        self.assertRejected()

    def test_missing_expected_failure_is_rejected(self):
        (self.tmp / "comparator" / "Hilbert10" / "ExpectedFailures" / "AlteredSemantics.lean").unlink()
        self.assertRejected()


if __name__ == "__main__":
    unittest.main()
