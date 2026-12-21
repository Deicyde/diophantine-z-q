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
SRC = ROOT / "source"
ENTRY = "ZInQBridge.RootNumber.Sign"
TOPS = {"ZInQBridge", "ZInQKernel", "ZInQ", "Submission", "ChallengeDeps"}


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


def headline(p):
    return p.read_text().split("def Headline : Prop :=", 1)[1].split("\n\n", 1)[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original", action="store_true")
    args = parser.parse_args()
    files = {'.'.join(p.relative_to(SRC).with_suffix('').parts): p for p in SRC.rglob("*.lean")}
    manifest = {}
    for line in (S / "inputs.sha256").read_text().splitlines():
        digest, rel = line.split("  ", 1)
        p = ROOT / rel
        need(p.is_file() and sha(p) == digest, f"Input differs from verified source: {rel}")
        manifest[p] = digest
    need(set(files.values()) == {p for p in manifest if SRC in p.parents}, "Module set changed")
    need({p.name for p in (ROOT / "comparator").iterdir() if p.name != ".DS_Store"} ==
         {"Challenge.lean"}, "Expected only the statement file")
    challenge = ROOT / "comparator/Challenge.lean"
    scope = imports(challenge.read_text())
    need(scope and all(n.startswith("Mathlib.") for n in scope), "Expected Mathlib imports only")
    expected = ("".join(f"import {n}\n" for n in scope)
                + "\nnamespace ZInQ\n\ndef Headline : Prop :="
                + headline(SRC / "ZInQKernel/Target.lean") + "\n\nend ZInQ\n")
    need(challenge.read_text() == expected, "Expected only the exact Headline proposition")
    need(not re.search(r"\b(axiom|sorry|admit|theorem)\b", expected), "Unexpected challenge declaration")
    need(headline(challenge) == headline(SRC / "ZInQKernel/Target.lean"), "The qualitative targets differ")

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
    print(f"Verified {len(manifest):,} inputs, including {len(seen):,} project modules and one independent challenge.")
    print(dict(sorted(collections.Counter(n.split('.')[0] for n in seen).items())))
    if not args.original:
        return
    base = S / "original"
    sync = runpy.run_path(str(base / "bridge/sync_kernel.py"))
    patches = sync["read_patch"]()
    matched = set()
    for module in sorted(files):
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
    print(f"All source files reproduce the original with exactly {len(matched)} adaptations.")


if __name__ == "__main__":
    main()
