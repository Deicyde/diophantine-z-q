# Simultaneous split-sextic prime shifts

For any nonempty finite list of shifts $\beta\in\mathbb Q$, there exist
$s\in\mathbb Q$ and a positive integer $D$ divisible by $14$ such
that at each $\xi=s+\beta$, all six $D(\xi-\theta)$ for roots
$\theta$ of $G$ are distinct primes $p>25$ congruent to $17\bmod312$,
prime to $D$, and $\xi-\theta>2$.

**Proof sketch.** Choose $D_0$ divisible by $14$ clearing all shifts.
Choose an integer $m$ so the six progression indices for each
shift are $m+D_0(\beta-\theta)>2D_0$. Apply the dense-prime
progression theorem to the residue class $17\bmod312$ above
$\max(25,D_0)$, after proving its positive relative upper density.
For progression start $q_0$ and difference $v_0>0$, put
$D=D_0v_0$ and $s=(q_0+mv_0)/D$. The prescribed entries of the
single progression are the desired primes. They exceed $v_0$
and $D_0$, so they are prime to $D$.

## Depends on

- [The split sextic](../height/sextic.md)

## Proof depends on

- [Szemerédi's theorem in the primes holds](../../../route-ap/green-tao/dense-theorem.md)
- [Dirichlet density gives relative upper density](../../../route-ap/density/dirichlet-density.md)

## Sources

- [Prime progression construction in Lemma 5.6](../../../../sources/bhargava-burungale.md#squaring-the-index)
