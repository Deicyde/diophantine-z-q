# Finite split-prime sign obstruction for a fixed curve list

Draft inherited-proof slice of #183. This is a fixed-list exclusion
statement, not a defining specialization, a height bound, or an
effective exceptional-set construction.

## Claim and interfaces

Fix the three rational shifts, a finite list of proper closed subsets of
the projective plane over the algebraic closure, and a nonzero fixed
factor k*. On the surviving open chart write f=F/G0 and let delta be the
product of the six shifted linear functions from the pinned carrier
source. Points on the excluded lines are not part of this statement.
Use the alternate carrier of #191–#196. Over $K=\mathbb Q(\sqrt2)$
its equation is $y^2=x^3-\Gamma x$, with $\Gamma=3(7-4\sqrt2)^2$.
Write $T=(0,0)$ and let $C=[n]R+\tau$, where $n\ne0$ may have
**either** parity and $\tau\in\{O,T\}$. In the surviving chart the
[alternate source identities](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/alternate_carrier_20261213/transfer.md#2-source-branches-and-all-depth-parity)
give $f=W^2/(\ell t(C))$ and
$t(C)^2=\operatorname{Nm}_{K/\mathbb Q}(1-\Gamma/x(C)^2)$.
The relevant factors are nonzero.

At the selected good split primes impose $v_q(\ell)=0$ and $v_q(\chi)=1$.
Use the coefficient bounds of #192 and the comparison hypotheses of
#191: the integral trace coefficients, the stated comparison
valuations, $v_q(\mu)=-1$, $v_q(C_0)\ge-2$, $v_q(\gamma)=0$ and integral
$\eta$. The reduction condition is that of #194 in both slots:
the order of $R$ is divisible by four and its last order-two double
is $T$. Then #191 gives even $v_q(AB)$ and the contact identity in
the alternate transfer gives odd $v_q(\delta)$. The local argument
below gives even $v_q(t(C))$, hence even $v_q(f)$; it **does not**
require $t(C)$ to be a unit.

There is a finite packet Q of such admissible prime sites and a choice
of one nonzero class of Lambda modulo each q in Q such that every
surviving rational point with ell=k*Lambda and these classes avoids all
members of the fixed list. This asserts compatible local classes at
distinct primes, not that an independently constrained global
coefficient-selection search ever produces them.

## Choose the list, field, and primes before the signs

Discard components contained in the excluded lines. At isolated
points, singularities and component intersections that remain on the
open chart, delta is a fixed nonzero algebraic value. Exclude the
finitely many rational primes at which one of those values is not a
unit. Choose a finite Galois field of definition for the geometric
normalizations, maps, and supports of the divisors of f and delta.
Include the base fields in #194. At each geometric place with odd
delta-order and even f-order, choose a uniformizer z and adjoin a square
root of the leading value of f/z^(2e), where 2e is that f-order. Use the
Galois closure. This includes negative even orders, and changing z
multiplies the leading value by a square.

Discard finitely many more primes: denominators, bad reduction,
vertical components, collisions of the finitely many marked sections,
nonunit leading constants, and primes dividing k*. On the remaining
smooth proper models the two divisors are horizontal sums of those
sections; the finite bad set can be enlarged to achieve this by
spreading out. Apply #194 with this fixed field and #196 with the
remaining prime class. Obtain distinct split primes Q and let M be the
LCM of the two actual marked reduction orders over all these primes.
The accepted packet bound 2^|Q| > 4M is more than enough.

## A point on a listed component forces every sign

A point on the smooth open part of a component lifts to its
normalization, and properness gives a reduction at q. If its delta
valuation is odd, it meets a unique section of the delta divisor. The
valuation is the section's multiplicity times a positive intersection
multiplicity. Both factors are odd. If the section is outside the
support of f, take f-order zero; otherwise the same intersection
multiplicity gives the f-valuation. Even f-valuation thus forces even
f-order. In the local expression f = z^(2e)u, the first factor is a
square and the reduction of the leading unit of u is a square because
q splits in the enlarged field. Thus the quadratic character of the
leading unit of f is +1. The exceptional points removed from the smooth
chart cannot have odd delta valuation at a selected prime. This
argument applies to constant nonzero chart functions as well.

## Choose simultaneous signs and realize their local classes

For fixed $\tau$, the two reductions of $C$ depend only on $n\bmod M$,
including all even classes. The leading-unit character of $t(C)$
depends only on those reductions, including when a slot is a pole.
Here is the local calculation from [Alternate Locks §3](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/alternate_carrier_20261213/gamma_minus_locks_20261212.md#3-leading-units-over-the-pole-at-t).
Set $g(C)=1-\Gamma/x(C)^2$. If the reduction is not $T$, this is a
unit with residue determined by the reduction, including the value 1
at $O$. The other two points of order two are excluded by #194.
If the reduction is $T$, take the formal parameter $z$ of $C+T$.
The translation $x(C)=-\Gamma/x(C+T)$ and formal expansion at $O$ give
\[
  g(C)=1-x(C+T)^2/\Gamma=(-1/\Gamma)z^{-4}(1+O(z)).
\]
Its valuation is a multiple of four. Its leading unit differs from
$-1/\Gamma$ by a fourth power in the residue field. In the two split
slots multiply the resulting units, using $-1/\Gamma$ in each pole
slot, to obtain a residue $u$. The actual leading unit of $t(C)^2$
differs from $u$ by a fourth power, and $v_q(t(C))$ is even. When
these reductions come from a surviving tuple, $u$ has a square root;
either root has the leading-unit character of $t(C)$, since $-1$ is
a square at $q$. Thus for all occurring residues there are at most
$2M$ vectors of characters, without assuming a unique lift or
integrality of $t(C)$.

The identity f=W^2/(ell t(C)) implies that a point on the list would
give equal leading characters for ell and t(C) at every selected
prime. Choose a sign vector outside those at most 2M possibilities.
Because k* is a unit, prescribing that character for ell at q is
equivalent to prescribing one of two characters for Lambda modulo q.
Each sign has a nonzero representative in the odd residue field.
The moduli for different q are coprime; by the Chinese remainder
theorem these classes give a single class modulo their product.
Congruence conditions at disjoint prime powers can be appended. A
condition already imposed at one of these primes must instead be
checked for compatibility; the CRT does not imply that compatibility.
## Compatibility for the alternate coefficients

The [alternate transfer, steps 2–5](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/alternate_carrier_20261213/transfer.md#4-height-transfer-and-order-of-choices)
first fixes the curve list and the finite splitting field used above.
Take $\alpha=\beta=\theta=-1$, $\eta=2$,
$\gamma=7^{10}/(1+120\cdot7^{10})$, and $k_*=1$. Exclude primes through
7, the prime 17, and the prescribed bad coefficient supports,
including those of $\gamma,\gamma\pm1$.

After fixing the split packet $Q$ and its sign classes, use the
[separate inert prime class in #195](https://github.com/elliotglazer/diophantine-z-q/pull/195).
It admits the prescribed nonzero residues at the split packet primes:
the finite inert-class field is unramified outside $2,3,17$, so its
intersection with the cyclotomic field of the split packet modulus is
trivial. This supplies eligible primes $\Lambda$ distinct from the
packet and the fixed bad primes. It does not show that they pass the
later global rejection tests.

Put $Q_*=\prod_{q\in Q}q$ and use the alternate values
\[
 \ell=\Lambda,\qquad \chi=Q_*/\Lambda,\qquad
 \kappa_B=7\chi/3,\qquad \mu=(\Lambda Q_*)^{-1}.
\]
For the [zero-witness choice](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/alternate_carrier_20261213/transfer.md#1-literal-rows-and-the-degenerate-fiber),
let $\alpha_i\in\{1,3,7\}$ be the three shifts, let
$c_i=\alpha_i+1+1/(4\alpha_i)$, and set
\[
 A_0=\ell,\quad B_0=\kappa_B\ell c_1c_2/c_3,\quad
 T_{g,0}=\gamma^2 A_0^2/B_0,\quad C_0=-\mu A_0(B_0+T_{g,0}).
\]
At each selected split prime the $c_i$ are units. Thus
$v_q(\ell)=0$, $v_q(\chi)=1$, $v_q(\mu)=-1$,
$v_q(B_0)=1$, $v_q(T_{g,0})=-1$, and $v_q(C_0)=-2$.
Together with the integral trace coefficients and #192, these are
exactly the hypotheses needed in the split-prime parity step.
The earlier centered construction's progression for the auxiliary
integer $c$ is not used by this alternate carrier.

## Scope of verification

The counting and local-to-global implication above are proof
arguments, not inferred from finite experiments. The later global rejection tests and their termination remain to be
checked independently. The fixed curve list is an input here; its effective
construction and the Vojta/height interfaces are not part of this slice.

Sources: [pinned split argument](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/center35_20261212/split.md),
[alternate carrier transfers](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/alternate_carrier_20261213/transfer.md),
[#191](https://github.com/elliotglazer/diophantine-z-q/pull/191),
[#192](https://github.com/elliotglazer/diophantine-z-q/pull/192),
[#194](https://github.com/elliotglazer/diophantine-z-q/pull/194),
and [#196](https://github.com/elliotglazer/diophantine-z-q/pull/196).
