#!/usr/bin/env python3
"""Check the Lean sources, the challenge statements and the solution's import closure.

Each of the three challenge files of comparator/ imports only Mathlib and holds definitions and one theorem
whose proof is left open. comparator/solution.lean proves the three theorems and imports everything else. It
cannot import a challenge, so a module of src/ repeats each challenge's definitions.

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
# order and by full name, and its other code, line for line. "proof" is the file of src/ that repeats the
# definitions. openai/math declares names that change how a definition compiles (`MvPolynomial.coeff`), so
# the copy of challenge.lean must also have the challenge's imports.
CHALLENGES = {
    "challenge": {
        "proof": "src/BoundedStatement.lean",
        "same imports": True,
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
    },
    "Mazur": {
        "proof": "src/Corollaries/Mazur.lean",
        "definitions": ["ZInQ.Mazur.rationalPoints", "ZInQ.Mazur.MazurConjecture"],
        "code": ["namespace ZInQ.Mazur",
                 "theorem conjecture_false : ¬ MazurConjecture := by",
                 "  sorry",
                 "end ZInQ.Mazur"],
    },
    "Hilbert10Q": {
        "proof": "src/Corollaries/Hilbert10Q.lean",
        "definitions": ["ZInQ.Hilbert10.PolynomialCode", "ZInQ.Hilbert10.codeVariable",
                        "ZInQ.Hilbert10.decodePolynomial", "ZInQ.Hilbert10.decodeCode",
                        "ZInQ.Hilbert10.RatCodeSolvable"],
        "code": ["namespace ZInQ.Hilbert10",
                 "open MvPolynomial",
                 "theorem rationals_undecidable : ¬ ComputablePred RatCodeSolvable := by",
                 "  sorry",
                 "end ZInQ.Hilbert10"],
    },
}
COMPARATOR = {ENTRY}
# verify.sh compiles the challenge files apart from the project; no module of the solution may import one.
APART = {name + ".lean" for name in CHALLENGES}
BOUNDS = {"ConstantsBound", "HeightBound", "TemplateBound", "SizeAssembly"}
COROLLARIES = {"Corollaries.Mazur", "Corollaries.Hilbert10Q", "Corollaries.Hilbert10Z",
               "ZInQKernel.Contrib.H10Reduction"}
# The port of cameronfreer/hilbert10.
VENDORED_H10 = "ZInQKernel.Contrib.Hilbert10."
STATEMENT = "BoundedStatement"
TOPS = {"ZInQBridge", "ZInQKernel", "ZInQ", "Submission", "ChallengeDeps", "Corollaries", STATEMENT, ENTRY} | BOUNDS
# Documentation and licences of the proof that sit beside the modules in src/.
SRC_DOCS = {"README.md", "LICENSE", "NOTICE", "THIRD_PARTY_NOTICES.md", "CONTRIBUTORS.md"}
# Words that may not occur in a challenge's definitions: other declarations, placeholders and new syntax.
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


def definitions(text):
    """The definitions of a file, by full name: each starts at an unindented `def` or `abbrev` and runs through
    the indented lines of code after it, and its name is prefixed by the namespaces open at that line. Also
    return the other lines of code."""
    found, rest, current, scopes = {}, [], None, []
    for s in code(text).splitlines():
        s = s.rstrip()
        if not s:
            continue
        m = re.match(r"(?:noncomputable\s+)?(?:def|abbrev)\s+(\S+)", s)
        if m:
            name = ".".join([n for kind, n in scopes if kind == "namespace"] + [m[1]])
            need(name not in found, f"Repeated definition {name}")
            current = found.setdefault(name, [])
        elif not s[:1].isspace():
            current = None
            scope = re.fullmatch(r"(namespace|section|end)\s+(\S+)", s)
            if scope and scope[1] != "end":
                scopes.append((scope[1], scope[2]))
            elif scope:
                need(scopes and scopes[-1][1] == scope[2], f"Unmatched `{s}`")
                scopes.pop()
        (rest if current is None else current).append(s)
    need(not scopes, "Unclosed namespace or section")
    return {name: "\n".join(lines) for name, lines in found.items()}, rest


def check_challenge(name):
    """A challenge file imports only Mathlib and holds its definitions and one open theorem. The proof repeats
    each of those definitions under the same name with the same text."""
    spec, rel = CHALLENGES[name], name + ".lean"
    text = (CMP / rel).read_text()
    scope = imports(text)
    need(scope and all(n.startswith("Mathlib.") for n in scope), f"{rel} must only import Mathlib")
    found, rest = definitions(text)
    need(list(found) == spec["definitions"], f"Unexpected definitions in {rel}: {list(found)}")
    need(rest[:len(scope)] == ["import " + n for n in scope] and rest[len(scope):] == spec["code"],
         f"Unexpected code in {rel}: expected its imports, its definitions and the open theorem")
    proof = (ROOT / spec["proof"]).read_text()
    need(not spec.get("same imports") or imports(proof) == scope,
         f"{spec['proof']} must have the imports of {rel}")
    repeated, _ = definitions(proof)
    for full, body in found.items():
        need(not re.search(DEFINITIONS_FORBIDDEN, body), f"Unexpected declaration or syntax in {full} of {rel}")
        need(repeated.get(full) == body, f"{rel} and {spec['proof']} define {full} differently")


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
         {m + ".lean" for m in COMPARATOR} | APART | {"README.md"},
         "Expected exactly README.md, challenge.lean, Mazur.lean, Hilbert10Q.lean and solution.lean in comparator/")
    for p in SRC.rglob("*"):
        if p.is_file() and p.suffix != ".lean" and p.name != ".DS_Store":
            rel = p.relative_to(SRC)
            need(rel.as_posix() in SRC_DOCS or rel.parts[0] == "licences", f"Unexpected file in src/: {rel}")
    need((BOUNDS | COROLLARIES | {STATEMENT, "ZInQBridge.RootNumber.Sign", VENDORED_H10 + "Endpoints"}) <= files.keys(),
         "Missing proof file")
    need(not ({n.split(".", 1)[0] for n in files} & (COMPARATOR | set(CHALLENGES))), "Ambiguous comparison module")
    files.update({name: CMP / (name + ".lean") for name in COMPARATOR})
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
    for name in BOUNDS | COROLLARIES | vendored | {STATEMENT, ENTRY}:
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
            need(top not in CHALLENGES, f"{n} imports {dep}, a challenge file")
            if top in TOPS:
                pending.append(dep)
    need(seen == set(files), f"Unreachable project modules: {sorted(set(files) - seen)}")
    print(f"All {len(seen) - 1:,} src/ modules are in the import closure of {ENTRY}; "
          f"the three challenge files are outside it.")
    print(dict(sorted(collections.Counter(n.split('.')[0] for n in seen).items())))


if __name__ == "__main__":
    main()
