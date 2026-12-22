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
Assume the checked carrier identities for surviving rational solutions:
C=nR+tau with n odd and tau in {O,T0}, t(C)^2 given by the reduction
formula in the carrier, and f=W^2/(ell t(C)), with the indicated terms
nonzero. At each selected good split prime q (away from 2, 3, 5, 7 and
the finite coefficient exceptions), q appears exactly once in Theta0.
Impose v_q(ell)=0, v_q(chi)=1, v_q(gamma)=0, integral alpha and beta in
both slots, and the prescribed nonsquare character (-10c | q)=-1. By the local parity and signed-root
bounds of #191 and #192, specialized at that prime, these conditions
force v_q(delta) odd, t(C) a unit, and v_q(f) even. The two reduction
orders of R are divisible by four by the prime condition of #194.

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

For fixed tau, all pairs of reductions of C depend only on n modulo M,
including negative n. t(C) is a unit. Its square is determined by the
same pair of reductions, so its leading character depends on that
pair: the two possible roots differ by -1, a square at all selected
primes. Counting only labels that can occur gives at most 2M sign
vectors. This count requires no unique lifting from reductions.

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
## Compatibility for the pinned Center 35 coefficients

Section 3 of the pinned coefficient note chooses the finite curve list
before this prime packet. It fixes alpha=beta=theta,
gamma=7^10/(1+120*7^10), and k*=1, and excludes their bad places.
After fixing Q choose a positive integer c congruent to 1 modulo 12,
coprime to 35, and satisfying (-10c | q)=-1 at every q in Q. Such a c
exists: prescribe any nonzero residue at 5 and 7 and an appropriate
nonzero residue independently at each selected q>7, then use CRT.
In particular c is coprime to every q in Q.

Next prescribe Lambda modulo 8, 7, and 5 to be 3, 3, and 2, respectively;
prescribe 1 modulo c and the chosen character at each q in Q.
The moduli are coprime and every selected class is reduced. For an
eligible prime Lambda distinct from the fixed bad primes, including Q,
put Theta0=Lambda times the product of Q, ell=Lambda, and chi=15 Theta0.
At each q in Q this gives exactly v_q(Theta0)=v_q(chi)=1 and
v_q(ell)=0, without an independent choice of chi. The fixed gamma is
a unit there by exclusion. For the other conditions at Lambda, quadratic
reciprocity gives (7 | Lambda)=-(3 | 7)=1 and
(c | Lambda)=(Lambda | c)=1, interpreted as a Jacobi symbol on the
right (if c=1 the equality is immediate). The three symbols for -1,
2, and 5 are all -1, so (-10c | Lambda)=-1. Neither a prime c nor any
restriction on its factorization is needed.

This verifies the progression and the same-prime compatibility used
by this slice. It does not show that a prime in the progression passes
the later global rejection tests.


## Scope of verification

The counting and local-to-global implication above are proof
arguments, not inferred from finite experiments. The later global rejection tests and their termination remain to be
checked independently. The fixed curve list is an input here; its effective
construction and the Vojta/height interfaces are not part of this slice.

Sources: [pinned split argument](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/center35_20261212/split.md),
[pinned coefficient choice §3](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/center35_20261212/coefficients.md#3-split-primes-characters-and-fixed-coefficients),
[#191](https://github.com/elliotglazer/diophantine-z-q/pull/191),
[#192](https://github.com/elliotglazer/diophantine-z-q/pull/192),
[#194](https://github.com/elliotglazer/diophantine-z-q/pull/194),
and [#196](https://github.com/elliotglazer/diophantine-z-q/pull/196).
