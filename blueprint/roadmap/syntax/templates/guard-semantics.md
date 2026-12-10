# Semantics of the guard template

For all $P_0,P_1,P_2\in\mathbb Q^5$,
$$\mathrm{Rel}_{\mathtt{multiply.guard}}(P_0,P_1,P_2)\iff\neg\,\exists\,(a,b,c)\in\mathbb Z^3:\
|a|,|b|,|c|\le T,\ ab\ne c,\ (P_0,P_1,P_2)=(\iota(a),\iota(b),\iota(c)).$$
That is, the zero set of $G_T$ over $\mathbb Q$ is exactly the finite set of false triples
of codes in the box, and the guard holds exactly off that set. Nothing here bounds or
evaluates $T$.

**Proof sketch.** By the inverse-witness statement the relation holds exactly when
$G_T(P_0,P_1,P_2)\ne0$. By the zero-set statement of the false-triple product, $G_T$ vanishes at
$x\in\mathbb Q^{15}$ exactly when $x$ is the tuple of the fifteen coordinates of
$(\iota(a),\iota(b),\iota(c))$, in point-major order, for some false triple $(a,b,c)$ in the box.
The fifteen coordinates of $(P_0,P_1,P_2)$, in point-major order, form that tuple exactly when
$(P_0,P_1,P_2)=(\iota(a),\iota(b),\iota(c))$.

## Depends on

- [The guard template](template-guard.md)
- [The codes of multiples of the generator](../../model/curve/point-codes.md)

## Proof depends on

- [Inverse witnesses](../nonzero-gadgets.md)
- [Sums of squares and products over the rationals](../language/sum-of-squares-semantics.md)
- [The finite false-triple product](../constants/guard-product.md)

## Sources

- [Appendix C.1](../../../sources/syntax-locators.md#appendix-c1-scalar-nodes)
- [Section 2.2](../../../sources/syntax-locators.md#section-22-catalogue-and-formal-multiple)
