# Gaussian witnesses at split primes

When $n_1^2=n_2$ and $p>25$ with $p\equiv17\bmod312$, auxiliary
points satisfying the local conditions exist at each place of $L$
above $p$.

**Proof sketch.** The specified residue class splits in $L$, gives
ordinary reduction, and makes $E^\sigma$ a nonsquare twist.
Identify Frobenius with $\pi\in\mathbb Z[i]$ of norm $p$ and the
conjugate Frobenius with $-\pi$. Full two-torsion gives
$\pi\equiv1\bmod2$. Use $U_j=[(1-\pi)/2]P_j$ and
$V_j=[(1+\pi)/2]P_j$. The halves are Gaussian integers and $P_j$ is
a double over $F$, so the reductions are in the required kernels.
Prove nonvanishing of the denominator logarithms and truncations.
The exact logarithm ratios equal $n_j$, and the relative
truncation estimate gives the desired congruences.

## Depends on

- [The local squaring conditions](local-conditions.md)

## Proof depends on

- [The formal logarithm of a short Weierstrass curve](../../../multiplication/local/formal-logarithm.md)
- [The isometry range of the formal logarithm](../../../multiplication/local/logarithm-isometry.md)

## Sources

- [Witnesses in Lemma 5.2](../../../../sources/bhargava-burungale.md#squaring-the-index)
