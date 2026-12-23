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

    def fresh(self):
        """A new unaltered copy, for a test that alters the tree more than once."""
        self.tearDown()
        self.setUp()

    def test_current_tree_passes(self):
        self.run_check()

    # The three challenge files: definitions and one theorem whose proof is left open.

    def test_second_theorem_in_a_challenge_is_rejected(self):
        for name in source.CHALLENGES:
            with self.subTest(name):
                self.fresh()
                self.append(f"comparator/{name}.lean", "\ntheorem extra : True := trivial\n")
                self.assertRejected()

    def test_notation_in_a_challenge_is_rejected(self):
        self.append("comparator/Mazur.lean", "\nlocal notation \"always\" => True\n")
        self.assertRejected()

    def test_proved_theorem_in_a_challenge_is_rejected(self):
        self.alter("comparator/Mazur.lean", "theorem conjecture_false : ¬ MazurConjecture := by\n  sorry",
                   "theorem conjecture_false : ¬ MazurConjecture := by\n  exact fun h => absurd h (by simp)")
        self.assertRejected()

    def test_changed_theorem_in_a_challenge_is_rejected(self):
        for name, old, new in (
                ("challenge", "theorem headline_bounded : Bounds.target := by",
                 "theorem headline_bounded : Bounds.target ∨ True := by"),
                ("Mazur", "theorem conjecture_false : ¬ MazurConjecture := by",
                 "theorem conjecture_false : ¬ ¬ MazurConjecture := by"),
                ("Hilbert10Q", "theorem rationals_undecidable : ¬ ComputablePred RatCodeSolvable := by",
                 "theorem rationals_undecidable : ¬ ¬ ComputablePred RatCodeSolvable := by")):
            with self.subTest(name):
                self.fresh()
                self.alter(f"comparator/{name}.lean", old, new)
                self.assertRejected()

    def test_second_sorry_in_a_challenge_is_rejected(self):
        self.alter("comparator/Hilbert10Q.lean", "def decodeCode (k : ℕ) : PolynomialCode :=\n",
                   "def decodeCode (k : ℕ) : PolynomialCode := sorry\ndef unused (k : ℕ) : PolynomialCode :=\n")
        self.assertRejected()

    def test_changed_definition_in_a_challenge_is_rejected(self):
        for name, old, new in (
                ("challenge", "def maxVariables : ℕ := 292890231498", "def maxVariables : ℕ := 292890231499"),
                ("Mazur", "Finite (ConnectedComponents (closure (rationalPoints S)))",
                 "Finite (closure (rationalPoints S))"),
                ("Hilbert10Q", "(decodePolynomial a.1 (decodeCode a.2)) = 0",
                 "(decodePolynomial a.1 (decodeCode a.2)) = 1")):
            with self.subTest(name):
                self.fresh()
                self.alter(f"comparator/{name}.lean", old, new)
                self.assertRejected()

    def test_changed_definition_in_the_solution_copy_is_rejected(self):
        for name, old, new in (
                ("challenge", "def maxVariables : ℕ := 292890231498", "def maxVariables : ℕ := 292890231499"),
                ("Mazur", "Finite (ConnectedComponents (closure (rationalPoints S)))",
                 "Finite (closure (rationalPoints S))"),
                ("Hilbert10Q", "  if h : k < n then X ⟨k, h⟩ else 0", "  if h : k < n then X ⟨k, h⟩ else 1")):
            with self.subTest(name):
                self.fresh()
                self.alter(f"comparator/SolutionDefinitions/{name}.lean", old, new)
                self.assertRejected()

    def test_definition_moved_to_another_namespace_is_rejected(self):
        self.alter("comparator/SolutionDefinitions/challenge.lean",
                   "def maxVariables : ℕ := 292890231498\n",
                   "end Bounds\ndef maxVariables : ℕ := 292890231498\nnamespace Bounds\n")
        self.assertRejected()

    def test_extra_definition_in_a_challenge_is_rejected(self):
        self.alter("comparator/Hilbert10Q.lean", "theorem rationals_undecidable",
                   "def Unused : Prop := True\n\ntheorem rationals_undecidable")
        self.assertRejected()

    def test_instance_in_a_challenge_is_rejected(self):
        self.alter("comparator/Hilbert10Q.lean", "theorem rationals_undecidable",
                   "instance : Inhabited PolynomialCode := ⟨[]⟩\n\ntheorem rationals_undecidable")
        self.assertRejected()

    def test_non_mathlib_import_in_a_challenge_is_rejected(self):
        for name in source.CHALLENGES:
            with self.subTest(name):
                self.fresh()
                p = self.tmp / "comparator" / f"{name}.lean"
                p.write_text("import ZInQKernel.Target\n" + p.read_text(encoding="utf-8"), encoding="utf-8")
                self.assertRejected()

    def test_other_imports_in_the_solution_copy_are_rejected(self):
        p = self.tmp / "comparator" / "SolutionDefinitions" / "challenge.lean"
        p.write_text("import Mathlib.Topology.Instances.Real.Lemmas\n" + p.read_text(encoding="utf-8"),
                     encoding="utf-8")
        self.assertRejected()

    def test_theorem_in_the_solution_copy_is_rejected(self):
        self.append("comparator/SolutionDefinitions/Mazur.lean", "\ntheorem extra : True := trivial\n")
        self.assertRejected()

    def test_extended_target_is_rejected(self):
        p = self.tmp / "comparator" / "SolutionDefinitions" / "Mazur.lean"
        text = p.read_text(encoding="utf-8")
        line = "def target : Prop := ¬ MazurConjecture\n"
        self.assertIn(line, text)
        p.write_text(text.replace(line, line + "  ∨ True\n"), encoding="utf-8")
        self.assertRejected()

    # The solution and the proof.

    def test_solution_importing_a_challenge_is_rejected(self):
        for name in source.CHALLENGES:
            with self.subTest(name):
                self.fresh()
                p = self.tmp / "comparator" / "solution.lean"
                p.write_text(f"import {name}\n" + p.read_text(encoding="utf-8"), encoding="utf-8")
                self.assertRejected()

    def test_proof_module_importing_a_challenge_is_rejected(self):
        self.alter("src/Corollaries/Mazur.lean", "import SolutionDefinitions.Mazur\n", "import Mazur\n")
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

    def test_axiom_in_the_vendored_proof_is_rejected(self):
        self.append("src/ZInQKernel/Contrib/Hilbert10/Endpoints.lean", "\naxiom extra : False\n")
        self.assertRejected()

    def test_extra_file_in_comparator_is_rejected(self):
        (self.tmp / "comparator" / "Extra.lean").write_text("theorem extra : True := trivial\n", encoding="utf-8")
        self.assertRejected()

    def test_missing_expected_failure_is_rejected(self):
        (self.tmp / "comparator" / "ExpectedFailures" / "AlteredSemantics.lean").unlink()
        self.assertRejected()

if __name__ == "__main__":
    unittest.main()
