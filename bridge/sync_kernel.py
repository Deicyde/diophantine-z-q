#!/usr/bin/env python3
"""Write bridge/kernel-src/: the kernel modules the bridge imports, adapted to Lean 4.34.1.

The bridge is compiled with Lean 4.34.1 and the Mathlib that openai/math pins; the kernel is on Lean 4.35.0. This
script starts from the imports of the files under bridge/ZInQBridge/, follows them through ../ZInQKernel/, through
the upstream helper snapshot ../lean/ZInQ/ and through the vendored Green-Tao proof ../ThirdParty/GreenTao/ that some
kernel modules import, applies kernel-4.34.1.patch to the files it names, and makes kernel-src/ hold exactly the
modules reached. It stops if a hunk of the patch no longer matches the source text line for line, or if the patch
names a file the bridge does not import.

A file is named by its module path in kernel-src/ and in the patch: `ZInQKernel/Foo.lean` for the kernel's
`ZInQKernel/Foo.lean`, `ZInQ/Foo.lean` for the snapshot's `lean/ZInQ/Foo.lean`, and `Submission/Foo.lean` for the
vendored `ThirdParty/GreenTao/Submission/Foo.lean`.
"""
import re
import sys
from pathlib import Path

BRIDGE = Path(__file__).resolve().parent
KERNEL_ROOT = BRIDGE.parent
OUT = BRIDGE / "kernel-src"
# The first component of a module name, and the folder of the repository that holds its files.
SOURCES = {
    "ZInQKernel": KERNEL_ROOT,
    "ZInQ": KERNEL_ROOT / "lean",
    "Submission": KERNEL_ROOT / "ThirdParty" / "GreenTao",
    "ChallengeDeps": KERNEL_ROOT / "ThirdParty" / "GreenTao",
}
# Of these, the names that are themselves a module with a file (`Submission.lean`, `ChallengeDeps.lean`). The
# kernel's root file `ZInQKernel.lean` imports every part of the kernel and is never copied.
ROOT_MODULES = {"Submission", "ChallengeDeps"}
PATCH = BRIDGE / "kernel-4.34.1.patch"

IMPORT = re.compile(r"(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)$")
HUNK = re.compile(r"@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")


def fail(message):
    sys.exit(f"sync_kernel: {message}")


def read_patch():
    """Return {path: [(first line, old lines, new lines)]} from a `git diff` of text files."""
    hunks = {}
    path = None
    lines = iter(PATCH.read_text(encoding="utf-8").split("\n"))
    for line in lines:
        if line.startswith("+++ "):
            if not line.startswith("+++ b/"):
                fail(f"unexpected patch header: {line}")
            path = line[len("+++ b/"):]
            hunks[path] = []
        elif line.startswith("@@"):
            match = HUNK.match(line)
            if path is None or not match:
                fail(f"unexpected hunk header: {line}")
            first, old_count, new_count = (int(match.group(i) or 1) for i in (1, 2, 4))
            old, new = [], []
            while len(old) < old_count or len(new) < new_count:
                body = next(lines, None)
                if body is None or body[:1] not in ("", " ", "-", "+"):
                    fail(f"{PATCH.name}: the hunk at line {first} of {path} is cut short")
                if body[:1] != "+":
                    old.append(body[1:])
                if body[:1] != "-":
                    new.append(body[1:])
            if len(old) != old_count or len(new) != new_count:
                fail(f"{PATCH.name}: the hunk at line {first} of {path} does not have the lengths it states")
            hunks[path].append((first, old, new))
    return hunks


def apply_hunks(path, text, hunks):
    lines = text.split("\n")
    shift = 0
    for first, old, new in hunks:
        at = first - 1 + shift
        if lines[at:at + len(old)] != old:
            fail(f"{PATCH.name} no longer matches {path} at line {first}; port the change and refresh the patch")
        lines[at:at + len(old)] = new
        shift += len(new) - len(old)
    return "\n".join(lines)


def imports(text):
    """The modules a Lean file imports: its header, read up to the first line that is not part of it."""
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    found = []
    for line in text.split("\n"):
        line = line.split("--")[0].strip()
        if not line or line in ("module", "prelude"):
            continue
        match = IMPORT.fullmatch(line)
        if not match:
            break
        found.append(match.group(1))
    return found


def main():
    patch = read_patch()
    queue = []
    for source in sorted((BRIDGE / "ZInQBridge").rglob("*.lean")):
        queue += imports(source.read_text(encoding="utf-8"))
    files = {}
    while queue:
        module = queue.pop()
        path = module.replace(".", "/") + ".lean"
        top = module.split(".")[0]
        if top not in SOURCES or (top == module and top not in ROOT_MODULES) or path in files:
            continue
        source = SOURCES[top] / path
        if not source.is_file():
            fail(f"the bridge needs {module}, but {source.relative_to(KERNEL_ROOT)} does not exist")
        text = source.read_text(encoding="utf-8")
        if path in patch:
            text = apply_hunks(path, text, patch[path])
        files[path] = text
        queue += imports(text)

    unused = sorted(set(patch) - set(files))
    if unused:
        fail(f"{PATCH.name} names files the bridge does not import: {', '.join(unused)}")

    for path, text in files.items():
        target = OUT / path
        if not target.is_file() or target.read_text(encoding="utf-8") != text:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text, encoding="utf-8")
    if OUT.is_dir():
        for stale in sorted(OUT.rglob("*.lean")):
            if stale.relative_to(OUT).as_posix() not in files:
                stale.unlink()
    print(f"kernel-src: {len(files)} modules, {len(patch)} of them adapted by {PATCH.name}")


if __name__ == "__main__":
    main()
