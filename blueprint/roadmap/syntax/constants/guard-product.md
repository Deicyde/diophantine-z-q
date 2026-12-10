# The finite false-triple product

For an integer $T$, a triple $(a,b,c)\in\mathbb Z^3$ is a false triple in the box if
$|a|,|b|,|c|\le T$ and $ab\ne c$. For such a triple write the fifteen coordinates of
$(\iota(a),\iota(b),\iota(c))$, in point-major order, as reduced fractions $A_j/B_j$ with
$B_j>0$ ($j=1,\dots,15$), and put $D_{abc}=\prod_{j=1}^{15}B_j$. The guard polynomial is
$$G_T(X_1,\dots,X_{15})=\prod_{\substack{(a,b,c)\in[-T,T]^3\\ ab\ne c}}\ \sum_{j=1}^{15}\Bigl(D_{abc}X_j-\frac{D_{abc}}{B_j}A_j\Bigr)^2\ \in\mathbb Z[X_1,\dots,X_{15}],$$
the product over the finite set of false triples (empty product $1$). Each factor has
integer coefficients because $B_j\mid D_{abc}$. The constructor
$\mathrm{guard}\ e\ (a_1,\dots,a_{15})$ denotes $G_{\mathrm{val}(e)}$ at the polynomials of its
argument nodes; the specification uses only $e=T$.

The polynomial is never expanded; its size is described by the size chapter. Its rational
zero set is the set of codes of the false triples: for $x\in\mathbb Q^{15}$, $G_T(x)=0$ exactly
when $x$ is the tuple of the fifteen coordinates of $(\iota(a),\iota(b),\iota(c))$, in
point-major order, for some false triple $(a,b,c)$ in the box.

The specification describes the coordinates of $\iota(n)$, $n>0$, through division
polynomials at $P_0$, namely $x_n=x(P_0)-\psi_{n+1}(P_0)\psi_{n-1}(P_0)/\psi_n(P_0)^2$ and
$y_n=\psi_{2n}(P_0)/(2\psi_n(P_0)^4)$, with $\iota(-n)$ obtained by negating the ordinate. These
are the coordinates of $[n]P_0$ by the multiplication-by-$n$ formulas, because $P_0$ has
infinite order; the definition here uses $\iota$ directly.

**Proof sketch.** At rational $x$ the factor of a false triple $(a,b,c)$ equals
$\sum_j\bigl(D_{abc}(x_j-A_j/B_j)\bigr)^2$, because $B_j\mid D_{abc}$. As $D_{abc}>0$, it
vanishes exactly when $x_j=A_j/B_j$ for every $j$, and the product vanishes exactly when one
of its factors does.

## Depends on

- [The codes of multiples of the generator](../../model/curve/point-codes.md)

## Informally uses

- [The multiplication-by-n formulas](../division-polynomial-multiplication.md)
- [Fixed point codes by division polynomials](../../model/descent/fixed-point-codes.md)

## Sources

- [Appendix C.1](../../../sources/syntax-locators.md#appendix-c1-scalar-nodes)
- [Section 2.2](../../../sources/syntax-locators.md#section-22-catalogue-and-formal-multiple)
