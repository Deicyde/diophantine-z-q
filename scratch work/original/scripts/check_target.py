#!/usr/bin/env python3
"""Check that ZInQ.FrozenTarget states upstream's frozen main theorem token for token, and that ZInQ.Headline states
the maintainer's pick of 2026-12-13, which docs/DECISIONS.md records, token for token."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]

HEADLINE = ('∃ n : ℕ, ∃ P : MvPolynomial (Fin (n + 1)) ℤ, ∀ q : ℚ, '
            '(∃ w : Fin n → ℚ, MvPolynomial.eval₂ (Int.castRingHom ℚ) (Fin.cons q w) P = 0) ↔ '
            '∃ z : ℤ, (z : ℚ) = q')
END = re.compile(r'\n(?:/--|end ZInQ)')


def flat(s):
    return re.sub(r'\s+', ' ', s).strip()


def after(text, s, where):
    """The position just after `s`, which must occur exactly once in `text`."""
    if text.count(s) != 1:
        sys.exit(f'{where} must contain `{s}` exactly once')
    return text.index(s) + len(s)


def body(text, name):
    """Where the body of `def name : Prop :=` ends (the next docstring or the end of the namespace), and the body."""
    i = after(text, f'def {name} : Prop :=', 'ZInQKernel/Target.lean')
    decls = re.findall(rf"\b(?:def|abbrev|theorem|lemma|opaque|axiom|instance|irreducible_def)\s+(?:\S*\.)?«?{name}»?"
                       rf"(?![\w'!?.])", text)
    m = END.search(text, i)
    if len(decls) != 1 or not m:
        sys.exit(f'ZInQKernel/Target.lean must declare {name} once, then a docstring or the end of the namespace')
    return m.start(), flat(text[i:m.start()])


frozen = (ROOT / 'lean/Frozen/BoundedIntegerPolynomial.lean').read_text(encoding='utf-8')
target = (ROOT / 'ZInQKernel/Target.lean').read_text(encoding='utf-8')
i = after(frozen, 'theorem exists_bounded_integer_polynomial_defining_integers :', 'The frozen file')
j = frozen.find(':= by', i)
if j < 0:
    sys.exit('The frozen statement must end with `:= by`')
a = flat(frozen[i:j])
e, b = body(target, 'FrozenTarget')
if a != b:
    print('FrozenTarget differs from the frozen statement:\n  frozen: ' + a + '\n  target: ' + b)
    sys.exit(1)
print('FrozenTarget matches lean/Frozen/BoundedIntegerPolynomial.lean')
_, c = body(target, 'Headline')
if not re.fullmatch(r'\s*/--(?:(?!-/).)*-/\s*', target[e:target.index('def Headline : Prop :=')], re.S):
    sys.exit('Only a docstring may sit between FrozenTarget and Headline in ZInQKernel/Target.lean')
if c != HEADLINE:
    print('Headline differs from the pick:\n  pick:   ' + HEADLINE + '\n  target: ' + c)
    sys.exit(1)
print('Headline matches the pick of 2026-12-13')
