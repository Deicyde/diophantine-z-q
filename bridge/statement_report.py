#!/usr/bin/env python3
"""Report on the declarations that the statement of Theorem 5.3 depends on.

Run `lake env lean StatementDeps.lean` in bridge/ first; it writes statement-deps.tsv.

Without arguments this checks the kernel's declarations among them against kernel-4.34.1.patch, and fails if one of
them meets a line the patch changes: the statement the bridge proves must be compiled from the kernel's own text.

With --mathlib and --lean-src, the source trees of the kernel's Mathlib and of its Lean (`<toolchain>/src/lean`), it
also compares the text of the Mathlib and Lean declarations with the text in those trees and lists the ones that
differ. That measures how far the statement compiled here is from the statement the kernel compiles.
"""
import argparse
import collections
import subprocess
import sys
from pathlib import Path

import sync_kernel

BRIDGE = Path(__file__).resolve().parent
DEPS = BRIDGE / "statement-deps.tsv"
PACKAGES = BRIDGE / "openai-math" / "lean" / ".lake" / "packages"


def read_deps():
    """{(module, declaration): (first line, last line)} for the declarations that have source lines."""
    if not DEPS.is_file():
        sys.exit("statement_report: run `lake env lean StatementDeps.lean` first")
    decls, constants, unplaced = {}, 0, 0
    for line in DEPS.read_text(encoding="utf-8").splitlines():
        module, _kind, _constant, decl, first, last = line.split("\t")
        constants += 1
        if decl == "-":
            unplaced += 1
        else:
            decls[(module, decl)] = (int(first), int(last))
    print(f"{constants} constants in {len(decls)} declarations; {unplaced} constants have no source lines")
    return decls


def changed_spans():
    """{module: [(first, last)]}: the lines of each adapted kernel file that the patch changed."""
    spans = collections.defaultdict(list)
    for path, hunks in sync_kernel.read_patch().items():
        shift = 0
        for first, old, new in hunks:
            head = 0
            while head < min(len(old), len(new)) and old[head] == new[head]:
                head += 1
            tail = 0
            while tail < min(len(old), len(new)) - head and old[-1 - tail] == new[-1 - tail]:
                tail += 1
            start = first + shift + head
            spans[path[:-len(".lean")].replace("/", ".")].append((start, max(start, first + shift + len(new) - tail - 1)))
            shift += len(new) - len(old)
    return spans


def check_patch(decls):
    spans = changed_spans()
    kernel = {key: lines for key, lines in decls.items() if key[0].startswith("ZInQKernel.")}
    met = [(module, decl, first, last, lo, hi)
           for (module, decl), (first, last) in sorted(kernel.items())
           for lo, hi in spans.get(module, [])
           if lo <= last and first <= hi]
    patched = sorted({module for module, _ in kernel if module in spans})
    print(f"kernel: {len(kernel)} declarations in {len({m for m, _ in kernel})} modules; "
          f"adapted modules among them: {', '.join(patched) or 'none'}")
    for module, decl, first, last, lo, hi in met:
        print(f"  {decl} ({module}, lines {first}-{last}) meets changed lines {lo}-{hi}")
    print(f"kernel declarations that meet a line the patch changes: {len(met)}")
    return not met


class Tree:
    """The .lean files of a source tree, by module name, with an index of their lines for finding moved text."""

    def __init__(self, root):
        self.root = Path(root)
        self.files = {}
        self.index = None

    def lines(self, module):
        if module not in self.files:
            path = self.root / (module.replace(".", "/") + ".lean")
            self.files[module] = path.read_text(encoding="utf-8").split("\n") if path.is_file() else None
        return self.files[module]

    def holds_elsewhere(self, block, top):
        if self.index is None:
            self.index = collections.defaultdict(list)
            for path in sorted((self.root / top).rglob("*.lean")):
                text = path.read_text(encoding="utf-8").split("\n")
                for number, line in enumerate(text):
                    if line.strip():
                        self.index[line].append((text, number))
        return any(text[number:number + len(block)] == block for text, number in self.index.get(block[0], []))


def holds(lines, block):
    return any(lines[i:i + len(block)] == block for i in range(len(lines) - len(block) + 1) if lines[i] == block[0])


def compare(decls, old_roots, new_roots):
    counts = collections.Counter()
    differing = []
    for (module, decl), (first, last) in sorted(decls.items()):
        top = module.split(".")[0]
        if top == "ZInQKernel":
            continue
        if top not in new_roots:
            counts[(top, "not compared")] += 1
            continue
        block = old_roots[top].lines(module)[first - 1:last]
        new = new_roots[top].lines(module)
        if new is not None and holds(new, block):
            counts[(top, "same text, same module")] += 1
        elif new_roots[top].holds_elsewhere(block, top):
            counts[(top, "same text, another module")] += 1
        else:
            counts[(top, "text differs")] += 1
            differing.append(f"{module}\t{decl}\t{first}-{last}")
    for (top, what), count in sorted(counts.items()):
        print(f"{top}: {count} {what}")
    return differing


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--mathlib", help="source tree of the kernel's Mathlib")
    parser.add_argument("--lean-src", help="src/lean of the kernel's Lean toolchain")
    parser.add_argument("--list", help="write the declarations whose text differs to this file")
    args = parser.parse_args()
    decls = read_deps()
    ok = check_patch(decls)
    if args.mathlib and args.lean_src:
        prefix = subprocess.run(["lean", "--print-prefix"], cwd=BRIDGE, capture_output=True, text=True, check=True)
        old = {"Mathlib": Tree(PACKAGES / "mathlib"), "Init": Tree(Path(prefix.stdout.strip()) / "src" / "lean")}
        new = {"Mathlib": Tree(args.mathlib), "Init": Tree(args.lean_src)}
        differing = compare(decls, old, new)
        if args.list:
            Path(args.list).write_text("\n".join(differing) + "\n", encoding="utf-8")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
