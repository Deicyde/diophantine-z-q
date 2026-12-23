#!/usr/bin/env python3
"""Check the frozen target: its file keeps its bytes, and ZInQ.FrozenTarget states it token for token."""
from pathlib import Path
import hashlib
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
FROZEN = 'docs/frozen-target/BoundedIntegerPolynomial.lean'
FROZEN_SHA256 = '0889579ae56e75eca811af520eb4e18c9f697e163db408771b93fdbc651a95b9'
TARGET = 'src/ZInQKernel/Target.lean'


def statement(text, start, end):
    i = text.index(start)
    j = text.index(end, i)
    return re.sub(r'\s+', ' ', text[i:j]).strip(), j


def check(root):
    """Return None if the frozen target is intact, otherwise a description of the difference."""
    raw = (root / FROZEN).read_bytes()
    if hashlib.sha256(raw).hexdigest() != FROZEN_SHA256:
        return f'{FROZEN} differs from the frozen file'
    target = (root / TARGET).read_text(encoding='utf-8')
    a, _ = statement(raw.decode('utf-8'), '∃ P : MvPolynomial', ':= by')
    # ZInQ.FrozenTarget ends at the first blank line; a docstring, a declaration or the end of the
    # namespace must follow, so no term can continue the definition after that line.
    b, j = statement(target, '∃ P : MvPolynomial', '\n\n')
    if not re.match(r'\s*(/--|/-!|def |theorem |lemma |end )', target[j:]):
        return f'Unexpected text after ZInQ.FrozenTarget in {TARGET}'
    if a != b:
        return 'FrozenTarget differs from the frozen statement:\n  frozen: ' + a + '\n  target: ' + b
    return None


if __name__ == '__main__':
    error = check(ROOT)
    if error:
        print(error)
        sys.exit(1)
    print(f'FrozenTarget in {TARGET} matches {FROZEN}')
