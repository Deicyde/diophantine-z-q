#!/usr/bin/env python3
"""Report on the declarations that the statements the bridge proves depend on.

Run `lake env lean StatementDeps.lean` in bridge/ first; it writes statement-deps.tsv.

Without arguments this checks, for each statement, the kernel's declarations among its dependencies against
kernel-4.34.1.patch, and fails if one of them meets a line the patch changes: a statement the bridge proves must be
compiled from the kernel's own text.

With --mathlib and --lean-src, the source trees of the kernel's Mathlib and of its Lean (`<toolchain>/src/lean`), it
also compares the text of the Mathlib and Lean declarations with the text in those trees and counts the ones that
differ. That measures how far a statement compiled here is from the statement the kernel compiles.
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
# Lean's own modules, which all live in one source tree.
LEAN_TOPS = ("Init", "Std", "Lean")


def top_of(module):
    return module.split(".")[0]


def read_deps():
    """{statement: {(module, declaration): (first line, last line)}}, for the declarations that have source lines."""
    if not DEPS.is_file():
        sys.exit("statement_report: run `lake env lean StatementDeps.lean` first")
    decls = collections.defaultdict(dict)
    constants, unplaced = collections.Counter(), collections.defaultdict(list)
    for line in DEPS.read_text(encoding="utf-8").splitlines():
        statement, module, _kind, constant, decl, first, last = line.split("\t")
        constants[statement] += 1
        if decl == "-":
            unplaced[statement].append((module, constant))
        else:
            decls[statement][(module, decl)] = (int(first), int(last))
    for statement in decls:
        print(f"{statement}: {constants[statement]} constants; {len(decls[statement])} declarations hold "
              f"{constants[statement] - len(unplaced[statement])} of them, and {len(unplaced[statement])} have no "
              f"source lines")
    return decls, unplaced


def changed_spans():
    """{module: [(first, last)]}: the lines of each adapted file that the patch changed, numbered as in kernel-src/."""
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
            last = max(start, first + shift + len(new) - tail - 1)
            spans[path[:-len(".lean")].replace("/", ".")].append((start, last))
            shift += len(new) - len(old)
    return spans


def check_patch(decls, unplaced):
    """Print, for each statement, its kernel declarations and the ones that meet a changed line; True if none does
    and every kernel constant under the statement has source lines to check."""
    spans = changed_spans()
    ok = True
    for statement, held in decls.items():
        blind = [(module, constant) for module, constant in unplaced[statement]
                 if top_of(module) in sync_kernel.SOURCES]
        for module, constant in blind:
            print(f"  {constant} ({module}) is a kernel constant without source lines: it cannot be checked")
        ok = ok and not blind
        kernel = {key: lines for key, lines in held.items() if top_of(key[0]) in sync_kernel.SOURCES}
        met = [(module, decl, first, last, lo, hi)
               for (module, decl), (first, last) in sorted(kernel.items())
               for lo, hi in spans.get(module, [])
               if lo <= last and first <= hi]
        adapted = sorted({module for module, _ in kernel if module in spans})
        print(f"{statement}: {len(kernel)} kernel declarations in {len({m for m, _ in kernel})} modules; "
              f"adapted modules among them: {', '.join(adapted) or 'none'}; "
              f"declarations that meet a line the patch changes: {len(met)}")
        for module, decl, first, last, lo, hi in met:
            print(f"  {decl} ({module}, lines {first}-{last}) meets changed lines {lo}-{hi}")
        ok = ok and not met
    return ok


class Tree:
    """The .lean files of a source tree, by module name, with an index of their lines for finding moved text."""

    def __init__(self, root):
        self.root = Path(root)
        self.files = {}
        self.index = {}

    def lines(self, module):
        if module not in self.files:
            path = self.root / (module.replace(".", "/") + ".lean")
            self.files[module] = path.read_text(encoding="utf-8").split("\n") if path.is_file() else None
        return self.files[module]

    def holds_elsewhere(self, block, top):
        if top not in self.index:
            index = self.index[top] = collections.defaultdict(list)
            for path in sorted((self.root / top).rglob("*.lean")):
                text = path.read_text(encoding="utf-8").split("\n")
                for number, line in enumerate(text):
                    if line.strip():
                        index[line].append((text, number))
        return any(text[number:number + len(block)] == block for text, number in self.index[top].get(block[0], []))


def holds(lines, block):
    return any(lines[i:i + len(block)] == block for i in range(len(lines) - len(block) + 1) if lines[i] == block[0])


def compare(decls, old_roots, new_roots):
    """Print per statement how many Mathlib and Lean declarations keep their text; return the ones that do not."""
    verdicts = {}
    differing = collections.defaultdict(list)
    for statement, held in decls.items():
        counts = collections.Counter()
        for (module, decl), (first, last) in sorted(held.items()):
            top = top_of(module)
            if top in sync_kernel.SOURCES:
                continue
            group = "Lean" if top in LEAN_TOPS else top
            if top not in new_roots:
                counts[(group, "not compared")] += 1
                continue
            key = (module, decl, first, last)
            if key not in verdicts:
                block = (old_roots[top].lines(module) or [])[first - 1:last]
                new = new_roots[top].lines(module)
                if not block:
                    sys.exit(f"statement_report: lines {first}-{last} of {module} are not in {old_roots[top].root}")
                if new is not None and holds(new, block):
                    verdicts[key] = "same text, same module"
                elif new_roots[top].holds_elsewhere(block, top):
                    verdicts[key] = "same text, another module"
                else:
                    verdicts[key] = "text differs"
            counts[(group, verdicts[key])] += 1
            if verdicts[key] == "text differs":
                differing[(module, decl, f"{first}-{last}")].append(statement)
        print(f"{statement}: "
              + "; ".join(f"{group}: {count} {what}" for (group, what), count in sorted(counts.items())))
    return differing


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--mathlib", help="source tree of the kernel's Mathlib")
    parser.add_argument("--lean-src", help="src/lean of the kernel's Lean toolchain")
    parser.add_argument("--list", help="write the declarations whose text differs, and the statements they are under, "
                                       "to this file")
    args = parser.parse_args()
    decls, unplaced = read_deps()
    ok = check_patch(decls, unplaced)
    if args.mathlib and args.lean_src:
        prefix = subprocess.run(["lean", "--print-prefix"], cwd=BRIDGE, capture_output=True, text=True, check=True)
        old_lean = Tree(Path(prefix.stdout.strip()) / "src" / "lean")
        new_lean = Tree(args.lean_src)
        old = {"Mathlib": Tree(PACKAGES / "mathlib"), **{top: old_lean for top in LEAN_TOPS}}
        new = {"Mathlib": Tree(args.mathlib), **{top: new_lean for top in LEAN_TOPS}}
        differing = compare(decls, old, new)
        print(f"declarations whose text differs, over all statements: {len(differing)}")
        if args.list:
            Path(args.list).write_text(
                "".join(f"{module}\t{decl}\t{lines}\t{', '.join(statements)}\n"
                        for (module, decl, lines), statements in sorted(differing.items())), encoding="utf-8")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
