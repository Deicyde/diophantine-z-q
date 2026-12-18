# A prime in a prescribed odd residue class with given Legendre bits

Let $S$ be a finite set of odd primes, choose one bit $e_q$ for each
$q\in S$, and fix $r\in\{1,3,5,7\}$. There is a prime $\ell\notin S$
with $\ell\equiv r\pmod8$ and $[\ell/q]=e_q$ for every $q\in S$.
The prime may be chosen outside any further finite set.

**Proof sketch.** For each $q$ choose a nonzero residue of bit $e_q$.
The Chinese remainder theorem combines these residues with $r\bmod8$
to give a class coprime to $8\prod_{q\in S}q$. Dirichlet's theorem
supplies infinitely many primes in the class.

## Depends on

- [The descent system (2.2)](../kummer/system.md)

## Sources

- [Chinese remainders and Dirichlet in the prime construction](https://arxiv.org/html/2611.16130v2#S2.p14.2)
