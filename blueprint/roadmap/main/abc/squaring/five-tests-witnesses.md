# Index squaring supplies five shifted tests

If $n_2=n_1^2$, then for any fixed $m_0\ge1$ there exists a common
shift $s$ at which all five tests hold.

**Proof sketch.** Apply the prime-shift construction to the five
shifts. At each shift, $R=14\prod_{k=1}^6p_k/D^6>2$. The odd
valuation primes of $R$ are $2,7,p_1,\ldots,p_6$. The chosen
auxiliary triple for $p_k$ gives $W_k\equiv1$ at a place over
$p_k$. Check integrality at every place above $p_k$, so that
$w_0\equiv1\bmod p_k$ and $v_{p_k}(c)=1$. The odd valuation of $R$
at a split prime ensures every $R+X^2$ used is nonzero.
At $2,7$ the valuations of $R$ are $\le-5$, giving positive
valuations of $c$ and $v_2(c)\ge6$. Now $0<c<1$, the
squareclass of $c$ is $7\prod p_k$ with residue $7\bmod8$, and
outside these primes every valuation is even. The square
denominator and the conditions at 2 give witnesses for $D(c)$.

## Depends on

- [The five norm tests](norm-test.md)

## Proof depends on

- [Simultaneous prime shifts](prime-shifts.md)
- [Gaussian witnesses for the local conditions](local-witnesses.md)
- [The converse of the square-denominator criterion](../square-denominators/witnesses.md)

## Sources

- [Lemma 5.6](../../../../sources/bhargava-burungale.md#squaring-the-index)
