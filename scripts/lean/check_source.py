#!/usr/bin/env python3
"""Check the Lean sources, the three challenge statements and the solution's import closure.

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
CHALLENGES = {"challenge", "Mazur", "Hilbert10Q"}
COMPARATOR = CHALLENGES | {"solution"}
BOUNDS = {"ConstantsBound", "HeightBound", "TemplateBound", "SizeAssembly"}
COROLLARIES = {"Corollaries.Mazur", "Corollaries.Hilbert10Q", "ZInQKernel.Contrib.H10Reduction"}
TOPS = {"ZInQBridge", "ZInQKernel", "ZInQ", "Submission", "ChallengeDeps", "Corollaries"} | BOUNDS | COMPARATOR
# Documentation and licences of the proof that sit beside the modules in src/.
SRC_DOCS = {"README.md", "LICENSE", "NOTICE", "THIRD_PARTY_NOTICES.md", "CONTRIBUTORS.md"}
# One-line definitions that each challenge must contain as whole lines, not continued on the next line.
# ComparatorTest.lean checks the longer definitions.
REQUIRED = {
    "challenge": ["def target : Prop := BoundedHeadline maxVariables maxDegree maxAbsCoefficient"],
    "Mazur": ["def target : Prop := ¬ MazurConjecture"],
    "Hilbert10Q": ["def Hilbert10Z : Prop := ¬ ComputablePred IntCodeSolvable",
                   "def Hilbert10Q : Prop := ¬ ComputablePred RatCodeSolvable",
                   "def target : Prop := Hilbert10Z → Hilbert10Q"],
}
# Words that may not occur in the code of a challenge: declarations other than definitions, and new syntax.
CHALLENGE_FORBIDDEN = (r"\b(axiom|sorry|admit|theorem|lemma|opaque|unsafe|native_decide|instance|notation|"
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
    need({p.name for p in CMP.iterdir() if p.name != ".DS_Store"} == {m + ".lean" for m in COMPARATOR},
         "Expected exactly challenge.lean, Mazur.lean, Hilbert10Q.lean and solution.lean in comparator/")
    for p in SRC.rglob("*"):
        if p.is_file() and p.suffix != ".lean" and p.name != ".DS_Store":
            rel = p.relative_to(SRC)
            need(rel.as_posix() in SRC_DOCS or rel.parts[0] == "licences", f"Unexpected file in src/: {rel}")
    need((BOUNDS | COROLLARIES | {"ZInQBridge.RootNumber.Sign"}) <= files.keys(), "Missing proof file")
    need(not (COMPARATOR & files.keys()), "Ambiguous comparison module")
    files.update({name: CMP / (name + ".lean") for name in COMPARATOR})
    if args.recorded:
        manifest = set()
        for line in (S / "inputs.sha256").read_text().splitlines():
            digest, rel = line.split("  ", 1)
            p = ROOT / rel
            need(p.is_file() and sha(p) == digest, f"Input differs from verified source: {rel}")
            manifest.add(p)
        need(set(files.values()) == {p for p in manifest if p.suffix == ".lean"}, "Module set changed")
        need({ROOT / n for n in OTHER_INPUTS} <= manifest, "Missing recorded input")
        print(f"Verified {len(manifest):,} recorded input hashes.")
    for name in CHALLENGES:
        text = files[name].read_text()
        scope = imports(text)
        need(scope and all(n.startswith("Mathlib.") for n in scope), f"{name}.lean must only import Mathlib")
        need(not re.search(CHALLENGE_FORBIDDEN, code(text)), f"Unexpected declaration or syntax in {name}.lean")
        for s in REQUIRED[name]:
            need(defines(text, s), f"Missing or extended definition in {name}.lean: {s}")
    for name in BOUNDS | COROLLARIES | {"solution"}:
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
            if dep.split(".", 1)[0] in TOPS:
                pending.append(dep)
    need(seen == set(files), f"Unreachable project modules: {sorted(set(files) - seen)}")
    print(f"All {len(seen) - len(COMPARATOR):,} src/ modules and the {len(COMPARATOR)} comparator files "
          "are in the solution import closure.")
    print(dict(sorted(collections.Counter(n.split('.')[0] for n in seen).items())))


if __name__ == "__main__":
    main()
