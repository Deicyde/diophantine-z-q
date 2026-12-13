# The two-star prime configuration

The input pair $j,k$ consists of coprime positive squarefree
integers with $j\equiv7$ and $k\equiv1\pmod8$, each a square modulo
every prime dividing the other. Write $J,K$ for their prime supports.
A configuration has a first star on $J$ centred at $p_*\in J$, and a
second star centred at a new prime $p_0\equiv3\pmod8$ with leaves $K$.
Every original edge is subdivided by a distinct new prime
$\ell\equiv1\pmod8$. Write $L_J,L_K$ for the two sets of inserted primes.

For each inserted prime $\ell$ and other prime vertex $q$ the bits
$[q/\ell]$ and $[\ell/q]$ are $1$ at its two neighbours and $0$ at other
vertices. For $p\in J$ require $[p_0/p]=\deg(p)+y_p$, with the degree in
the first original star. The symbols between $p_0$ and primes in $K$
may take either value, subject to reciprocity.

## Depends on

- [The descent system (2.2)](../kummer/system.md)

## Sources

- [The two subdivided stars and symbol prescriptions](https://arxiv.org/html/2611.16130v2#S2.p14.1)
- [Selecting the second centre](https://arxiv.org/html/2611.16130v2#S2.p14.2)
