#!/usr/bin/env python3
"""Validate the portable Lake inputs. With --original, also replay the repository's compatibility patch in memory."""
import argparse
import collections
import hashlib
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parent.parent
S = ROOT / "scratch work"
SRC = ROOT / "src"
CMP = ROOT / "comparator"
ENTRY = "solution"
BOUNDS = {"ConstantsBound", "HeightBound", "TemplateBound", "SizeAssembly"}
TOPS = {"ZInQBridge", "ZInQKernel", "ZInQ", "Submission", "ChallengeDeps", "solution", "challenge"} | BOUNDS


def need(test, message):
    if not test:
        raise SystemExit(message)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def imports(text):
    # These sources use a single module per import, with optional public/meta/all modifiers.
    result = []
    for s in re.sub(r"/-.*?-/", "", text, flags=re.S).splitlines():
        line = s.split("--", 1)[0].strip()
        if not line or line in ("module", "prelude"):
            continue
        m = re.fullmatch(r"(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", line)
        if m is None:
            break
        result.append(m[1])
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original", action="store_true")
    parser.add_argument("--recorded", action="store_true", help="Also compare with the published digests.")
    args = parser.parse_args()
    files = {'.'.join(p.relative_to(SRC).with_suffix('').parts): p for p in SRC.rglob("*.lean")}
    need({p.name for p in CMP.iterdir()} == {"challenge.lean", "solution.lean"},
         "Expected only challenge.lean and solution.lean in comparator/")
    need(all(p.suffix == ".lean" for p in SRC.rglob("*") if p.is_file()), "Unexpected file in src/")
    need((BOUNDS | {"ZInQBridge.RootNumber.Sign"}) <= files.keys(), "Missing proof file")
    need(not ({"challenge", "solution"} & files.keys()), "Ambiguous comparison module")
    files.update({name: CMP / (name + ".lean") for name in ("challenge", "solution")})
    if args.recorded:
        manifest = set()
        for line in (S / "inputs.sha256").read_text().splitlines():
            digest, rel = line.split("  ", 1)
            p = ROOT / rel
            need(p.is_file() and sha(p) == digest, f"Input differs from verified source: {rel}")
            manifest.add(p)
        need(set(files.values()) == {p for p in manifest if SRC in p.parents or CMP in p.parents},
             "Module set changed")
        print(f"Verified {len(manifest):,} recorded input hashes.")
    text = files["challenge"].read_text()
    scope = imports(text)
    need(scope and all(n.startswith("Mathlib.") for n in scope), "Challenge must only import Mathlib")
    need(not re.search(r"\b(axiom|sorry|admit|theorem|opaque|unsafe|native_decide)\b", text),
         "Unexpected challenge declaration")
    need("def BoundedHeadline " in text and
         "def target : Prop := BoundedHeadline maxVariables maxDegree maxAbsCoefficient" in text,
         "Missing three-parameter challenge")
    for name in BOUNDS | {"solution"}:
        text = files[name].read_text()
        need(not re.search(r"\b(axiom|sorry|admit|sorryAx|unsafe|native_decide)\b", text),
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
    print(f"All {len(seen)-2:,} src/ modules and both comparator files are in the solution import closure.")
    print(dict(sorted(collections.Counter(n.split('.')[0] for n in seen).items())))
    if not args.original:
        return
    base = S / "original"
    sync = runpy.run_path(str(base / "bridge/sync_kernel.py"))
    patches = sync["read_patch"]()
    matched = set()
    originals = files.keys() - BOUNDS - {"challenge", "solution"}
    for module in sorted(originals):
        path = files[module]
        rel = path.relative_to(SRC).as_posix()
        top = module.split('.')[0]
        source = (base / "bridge" if top == "ZInQBridge" else sync["SOURCES"][top]) / rel
        text = source.read_text()
        if rel in patches:
            text = sync["apply_hunks"](rel, text, patches[rel])
            matched.add(rel)
        need(text.encode() == path.read_bytes(), f"Mismatch with original module {module}")
    need(matched == set(patches), "Patch coverage differs")
    print(f"All {len(originals):,} inherited modules reproduce the original with exactly {len(matched)} adaptations.")


if __name__ == "__main__":
    main()
