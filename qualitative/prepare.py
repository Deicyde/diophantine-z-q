#!/usr/bin/env python3
"""Assemble the checked Lean sources without editing the upstream kernel."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
FORK = "https://github.com/Deicyde/diophantine-z-q.git"
REV = "2eb9c7df9ac8cf34ac4188eebccc1c00047146a9"
TAU = ("ZInQKernel/Contrib/TauCeti/", "ZInQBridge/TauCetiMW/")


def tau_source():
    """Accept a local snapshot too. Every single imported file is checked below."""
    if os.environ.get("TAU_SOURCE"):
        return Path(os.environ["TAU_SOURCE"]).resolve()
    cache = ROOT / ".lake" / ("tau-" + REV)
    if not cache.exists():
        cache.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=cache.parent) as tmp:
            def git(*args):
                subprocess.run(["git", "-C", tmp, *args], check=True)
            git("init", "-q")
            git("remote", "add", "origin", FORK)
            git("sparse-checkout", "set", "--no-cone", *("/source/" + d for d in TAU))
            git("fetch", "-q", "--depth=1", "--filter=blob:none", "origin", REV)
            git("checkout", "-q", "--detach", REV)
            (Path(tmp) / "source").rename(cache)
    return cache


def upstream(rel):
    if rel.startswith("ZInQ/"):
        return ROOT.parent / "lean" / rel
    if rel.startswith(("Submission/", "Submission.lean", "ChallengeDeps.lean")):
        return ROOT.parent / "ThirdParty/GreenTao" / rel
    return ROOT.parent / rel


def main():
    output = ROOT / "source"
    proof = ROOT / "proof"
    targets = {}
    direct = {p.relative_to(proof).as_posix() for p in proof.rglob("*.lean")}
    tau = None
    for line in (ROOT / "audit/inputs.sha256").read_text().splitlines():
        digest, name = line.split("  ", 1)
        if not name.startswith("source/"):
            continue
        rel = name[len("source/"):]
        if Path(rel).is_absolute() or ".." in Path(rel).parts or not rel.endswith(".lean"):
            raise SystemExit(f"Invalid source path: {rel}")
        if rel in direct:
            src = proof / rel
        elif rel.startswith(TAU):
            if tau is None:
                tau = tau_source()
            src = tau / rel
        else:
            src = upstream(rel)
        if not src.is_file() or hashlib.sha256(src.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Missing or changed input: {src}")
        targets[rel] = src
    if direct - targets.keys() or len(targets) != 1369:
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
