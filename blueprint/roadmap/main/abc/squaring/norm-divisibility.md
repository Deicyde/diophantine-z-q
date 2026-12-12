# The norm test forces divisibility by the odd support

If $\mathcal C(P_1,P_2;\xi)$ holds, then
$M(\xi)^{24}\mid n_1^2-n_2$.

**Proof sketch.** For $p\mid M(\xi)$, $w=v_p(R)$ is positive and odd.
Above $p$, the parity separation gives
$v(H_R(X))=\max(0,w-2v(X))$. Failure of any local condition forces one
factor of $W_k$ to have valuation at least $w$, while all the factors
are integral. If every triple fails at every place above $p$,
the norm in the test is $1\bmod p^w$. Thus $v_p(w_0)\ge w$ and
$v_p(c)=-w$, contradicting the square denominator. A successful
triple at some place above $p$ gives the local divisibility.

## Depends on

- [The norm test](norm-test.md)
- [The odd prime support](../height/sextic.md)

## Proof depends on

- [The square-denominator obstruction](../square-denominators/obstruction.md)
- [Local divisibility](local-lemma.md)

## Sources

- [Lemma 5.4](../../../../sources/bhargava-burungale.md#squaring-the-index)
