#!/usr/bin/env python3
"""Check the Lean sources, the challenge statements and the solution's import closure.

Each of the three challenge files of comparator/ imports only Mathlib and holds definitions and one theorem
whose proof is left open. comparator/solution.lean proves the three theorems and imports everything else,
among it comparator/SolutionDefinitions/, which repeats the definitions of each challenge for the solution.

With --recorded, also compare every input with scripts/lean/inputs.sha256.
"""
import argparse
import collections
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
S = ROOT / "scripts" / "lean"
SRC = ROOT / "src"
CMP = ROOT / "comparator"
ENTRY = "solution"
# Each challenge file, by module name, with what it must hold besides its imports: its definitions, in
# order and by full name, and its other code, line for line. The lines of OPEN are the theorem whose proof
# is left open, with the namespace that only the theorem needs; the rest of the code is the frame of the
# definitions, which the solution's copy must repeat.
CHALLENGES = {
    "challenge": {
        "definitions": ["ZInQ.BoundedHeadline", "ZInQ.Bounds.referenceDegree", "ZInQ.Bounds.referenceCoefficient",
                        "ZInQ.Bounds.maxVariables", "ZInQ.Bounds.maxDegree", "ZInQ.Bounds.maxAbsCoefficient",
                        "ZInQ.Bounds.target"],
        "code": ["namespace ZInQ",
                 "namespace Bounds",
                 "end Bounds",
                 "namespace DegreeBound",
                 "theorem headline_bounded : Bounds.target := by",
                 "  sorry",
                 "end DegreeBound",
                 "end ZInQ"],
        "open": slice(3, 7),
    },
    "Mazur": {
        "definitions": ["ZInQ.Mazur.rationalPoints", "ZInQ.Mazur.MazurConjecture"],
        "code": ["namespace ZInQ.Mazur",
                 "theorem conjecture_false : ¬ MazurConjecture := by",
                 "  sorry",
                 "end ZInQ.Mazur"],
        "open": slice(1, 3),
    },
    "Hilbert10Q": {
        "definitions": ["ZInQ.Hilbert10.PolynomialCode", "ZInQ.Hilbert10.codeVariable",
                        "ZInQ.Hilbert10.decodePolynomial", "ZInQ.Hilbert10.decodeCode",
                        "ZInQ.Hilbert10.RatCodeSolvable"],
        "code": ["namespace ZInQ.Hilbert10",
                 "open MvPolynomial",
                 "theorem rationals_undecidable : ¬ ComputablePred RatCodeSolvable := by",
                 "  sorry",
                 "end ZInQ.Hilbert10"],
        "open": slice(2, 4),
    },
}
# The solution's copies of the challenges' definitions, and the solution.
DEFINITIONS = "SolutionDefinitions"
COMPARATOR = {f"{DEFINITIONS}.{name}" for name in CHALLENGES} | {ENTRY}
# The solutions that the checker must reject. verify.sh compiles them and the challenge files apart from the
# project; no module of the solution may import any of them.
EXPECTED_FAILURES = {"ExpectedFailures/WeakenedStatement.lean", "ExpectedFailures/AlteredSemantics.lean"}
APART = {name + ".lean" for name in CHALLENGES} | EXPECTED_FAILURES
# Top-level names of the modules that are compiled apart.
APART_TOPS = set(CHALLENGES) | {"ExpectedFailures"}
BOUNDS = {"ConstantsBound", "HeightBound", "TemplateBound", "SizeAssembly"}
COROLLARIES = {"Corollaries.Mazur", "Corollaries.Hilbert10Q", "Corollaries.Hilbert10Z",
               "ZInQKernel.Contrib.H10Reduction"}
# The port of cameronfreer/hilbert10.
VENDORED_H10 = "ZInQKernel.Contrib.Hilbert10."
TOPS = ({"ZInQBridge", "ZInQKernel", "ZInQ", "Submission", "ChallengeDeps", "Corollaries", DEFINITIONS, ENTRY}
        | BOUNDS)
# Documentation and licences of the proof that sit beside the modules in src/.
SRC_DOCS = {"README.md", "LICENSE", "NOTICE", "THIRD_PARTY_NOTICES.md", "CONTRIBUTORS.md"}
# One-line definitions that the solution's copies must contain as whole lines, not continued on the next line:
# the statements that the solution and the corollaries are written with.
REQUIRED = {
    "challenge": ["def target : Prop := BoundedHeadline maxVariables maxDegree maxAbsCoefficient"],
    "Mazur": ["def target : Prop := ¬ MazurConjecture"],
    "Hilbert10Q": ["def Hilbert10Z : Prop := ¬ ComputablePred IntCodeSolvable",
                   "def Hilbert10Q : Prop := ¬ ComputablePred RatCodeSolvable",
                   "def target : Prop := Hilbert10Z → Hilbert10Q"],
}
# Words that may not occur in the code of the solution's copies: declarations other than definitions, and new
# syntax. A challenge's definitions are compared with these copies, so the same holds for them.
DEFINITIONS_FORBIDDEN = (r"\b(axiom|sorry|admit|theorem|lemma|opaque|unsafe|native_decide|instance|notation|"
                         r"macro|macro_rules|syntax|elab|elab_rules|infix|infixl|infixr|prefix|postfix|"
                         r"binder_predicate)\b")
# Recorded inputs besides the Lean modules.
OTHER_INPUTS = ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "openai-math.rev", "scripts/lean/setup.sh")


def need(test, message):
    if not test:
        raise SystemExit(message)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def code(text):
    """The text without comments and docstrings: a heuristic, not a Lean lexer (strings and nesting are ignored)."""
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return "\n".join(line.split("--", 1)[0] for line in text.splitlines())


def defines(text, line):
    """Whether `line` is a whole line of code that the next line of code does not continue."""
    lines = [s.rstrip() for s in code(text).splitlines() if s.strip()]
    return any(s == line and (i + 1 == len(lines) or not lines[i + 1][:1].isspace())
               for i, s in enumerate(lines))


def definitions(text):
    """The definitions of a file, by full name: each starts at an unindented `def` or `abbrev` and runs through
    the indented lines of code after it, and its name is prefixed by the namespaces open at that line. Also
    return the other lines of code."""
    found, rest, current, spaces = {}, [], None, []
    for s in code(text).splitlines():
        s = s.rstrip()
        if not s:
            continue
        m = re.match(r"(?:noncomputable\s+)?(?:def|abbrev)\s+(\S+)", s)
        if m:
            name = ".".join(spaces + [m[1]])
            need(name not in found, f"Repeated definition {name}")
            current = found.setdefault(name, [])
        elif not s[:1].isspace():
            current = None
            scope = re.fullmatch(r"(namespace|end)\s+(\S+)", s)
            if scope and scope[1] == "namespace":
                spaces.append(scope[2])
            elif scope:
                need(spaces and spaces[-1] == scope[2], f"Unmatched `{s}`")
                spaces.pop()
        (rest if current is None else current).append(s)
    need(not spaces, f"Unclosed namespace {'.'.join(spaces)}")
    return {name: "\n".join(lines) for name, lines in found.items()}, rest


def check_challenge(name):
    """A challenge file imports only Mathlib and holds its definitions and one open theorem. The solution's copy
    has the same imports and the same frame, and defines each of the challenge's definitions with the same text."""
    spec, rel = CHALLENGES[name], name + ".lean"
    text = (CMP / rel).read_text()
    scope = imports(text)
    need(scope and all(n.startswith("Mathlib.") for n in scope), f"{rel} must only import Mathlib")
    found, rest = definitions(text)
    need(list(found) == spec["definitions"], f"Unexpected definitions in {rel}: {list(found)}")
    need(rest[:len(scope)] == ["import " + n for n in scope] and rest[len(scope):] == spec["code"],
         f"Unexpected code in {rel}: expected its imports, its definitions and the open theorem")
    copy_rel = f"{DEFINITIONS}/{rel}"
    copy = (CMP / copy_rel).read_text()
    need(imports(copy) == scope, f"{rel} and {copy_rel} import different modules")
    need(not re.search(DEFINITIONS_FORBIDDEN, code(copy)), f"Unexpected declaration or syntax in {copy_rel}")
    for s in REQUIRED[name]:
        need(defines(copy, s), f"Missing or extended definition in {copy_rel}: {s}")
    shared, frame = definitions(copy)
    kept = spec["code"][:spec["open"].start] + spec["code"][spec["open"].stop:]
    need(frame[len(scope):] == kept, f"{copy_rel} does not have the namespaces of {rel}")
    for full, body in found.items():
        need(shared.get(full) == body, f"{rel} and {copy_rel} define {full} differently")


def imports(text):
    # These sources use a single module per import, with optional public/meta/all modifiers.
    result = []
    for s in code(text).splitlines():
        line = s.strip()
        if not line or line in ("module", "prelude"):
            continue
        m = re.fullmatch(r"(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", line)
        if m is None:
            break
        result.append(m[1])
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recorded", action="store_true", help="Also compare with the recorded digests.")
    args = parser.parse_args()
    files = {'.'.join(p.relative_to(SRC).with_suffix('').parts): p for p in SRC.rglob("*.lean")}
    need({p.relative_to(CMP).as_posix() for p in CMP.rglob("*") if p.is_file() and p.name != ".DS_Store"} ==
         {m.replace(".", "/") + ".lean" for m in COMPARATOR} | APART | {"README.md"},
         "Expected exactly README.md, challenge.lean, Mazur.lean, Hilbert10Q.lean, solution.lean, a copy of each "
         "challenge's definitions in SolutionDefinitions/ and the two files of ExpectedFailures/ in comparator/")
    for p in SRC.rglob("*"):
        if p.is_file() and p.suffix != ".lean" and p.name != ".DS_Store":
            rel = p.relative_to(SRC)
            need(rel.as_posix() in SRC_DOCS or rel.parts[0] == "licences", f"Unexpected file in src/: {rel}")
    need((BOUNDS | COROLLARIES | {"ZInQBridge.RootNumber.Sign", VENDORED_H10 + "Endpoints"}) <= files.keys(),
         "Missing proof file")
    need(not ({n.split(".", 1)[0] for n in files} & ({n.split(".", 1)[0] for n in COMPARATOR} | APART_TOPS)),
         "Ambiguous comparison module")
    files.update({name: CMP / (name.replace(".", "/") + ".lean") for name in COMPARATOR})
    if args.recorded:
        manifest = set()
        for line in (S / "inputs.sha256").read_text().splitlines():
            digest, rel = line.split("  ", 1)
            p = ROOT / rel
            need(p.is_file() and sha(p) == digest, f"Input differs from verified source: {rel}")
            manifest.add(p)
        need(set(files.values()) | {CMP / rel for rel in APART} == {p for p in manifest if p.suffix == ".lean"},
             "Module set changed")
        need({ROOT / n for n in OTHER_INPUTS} <= manifest, "Missing recorded input")
        print(f"Verified {len(manifest):,} recorded input hashes.")
    for name in CHALLENGES:
        check_challenge(name)
    vendored = {n for n in files if n.startswith(VENDORED_H10)}
    for name in BOUNDS | COROLLARIES | vendored | {ENTRY}:
        need(not re.search(r"\b(axiom|sorry|admit|sorryAx|unsafe|native_decide)\b", code(files[name].read_text())),
             f"Unexpected declaration in {name}")
    seen, pending = set(), [ENTRY]
    while pending:
        n = pending.pop()
        if n in seen:
            continue
        need(n in files, f"Missing source for {n}")
        seen.add(n)
        for dep in imports(files[n].read_text()):
            top = dep.split(".", 1)[0]
            need(top not in APART_TOPS, f"{n} imports {dep}, which is compiled apart from the solution")
            if top in TOPS:
                pending.append(dep)
    need(seen == set(files), f"Unreachable project modules: {sorted(set(files) - seen)}")
    print(f"All {len(seen) - len(COMPARATOR):,} src/ modules and the {len(COMPARATOR)} comparator modules "
          f"are in the import closure of {ENTRY}; the three challenge files are outside it.")
    print(dict(sorted(collections.Counter(n.split('.')[0] for n in seen).items())))


if __name__ == "__main__":
    main()
