#!/usr/bin/env python3
"""Assemble the checked Lean sources without editing the upstream kernel."""
import hashlib
from pathlib import Path
import shutil

ROOT = Path(__file__).resolve().parent
# The commit of https://github.com/Deicyde/diophantine-z-q that the Tau Ceti modules in the
# repository's src/ were imported from. Nothing is fetched: the build reads the checked-in files.
REV = "abbf6066d340594257f5ceca0844a57f58a83610"
TAU = ("ZInQKernel/Contrib/TauCeti/", "ZInQBridge/TauCetiMW/")


def upstream(rel):
    if rel.startswith(TAU):
        return ROOT.parent / "src" / rel
    if rel.startswith("ZInQ/"):
        return ROOT.parent / "lean" / rel
    if rel.startswith(("Submission/", "Submission.lean", "ChallengeDeps.lean")):
        return ROOT.parent / "ThirdParty/GreenTao" / rel
    return ROOT.parent / rel


def main():
    output = ROOT / "src"
    proof = ROOT / "proof"
    targets = {}
    direct = {p.relative_to(proof).as_posix() for p in proof.rglob("*.lean")}
    for line in (ROOT / "audit/inputs.sha256").read_text().splitlines():
        digest, name = line.split("  ", 1)
        if not name.startswith("src/"):
            continue
        rel = name[len("src/"):]
        if Path(rel).is_absolute() or ".." in Path(rel).parts or not rel.endswith(".lean"):
            raise SystemExit(f"Invalid source path: {rel}")
        if rel in direct:
            src = proof / rel
        else:
            src = upstream(rel)
        if not src.is_file() or hashlib.sha256(src.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Missing or changed input: {src}")
        targets[rel] = src
    if direct - targets.keys() or len(targets) != 1373:
        raise SystemExit("The local proof files and verified source list disagree")
    if output.is_symlink():
        raise SystemExit("Expected an ordinary generated source directory")
    # A rerun never overwrites local edits. The following audit also rejects extra modules.
    for rel, src in targets.items():
        dest = output / rel
        if dest.is_symlink() or not dest.resolve().is_relative_to(output):
            raise SystemExit(f"Unexpected link: {dest}")
        if dest.exists():
            if dest.read_bytes() != src.read_bytes():
                raise SystemExit(f"Unexpected contents in generated file: {dest}")
        else:
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dest)
    print(f"Prepared {len(targets):,} verified Lean modules in {output}")


if __name__ == "__main__":
    main()
