# Torsion translation makes both valuations even at a prime dividing D

Let $p\mid D$ for odd positive squarefree $D$. Take a normalized
rational point in a nonzero class with divisor pair $(d(a),d(b))$.
Its translate by $a_p(D,0)+b_p(0,0)$ is an affine point $(X,Y)$
with $Y\ne0$, and its Kummer pair is represented by
$$d(a)D^{a_p}(-1)^{b_p},\qquad
d(b)D^{b_p}(-1)^{b_p}2^{a_p}.$$
Both coordinates have even valuation at $p$.

**Proof sketch.** Translation multiplies by $(D,2)$ to the power
$a_p$ and $(-1,-D)$ to the power $b_p$. Since $v_p(D)=1$ and
$p\ne2$, this changes the parities by $a_p$ and $b_p$, respectively.
The translated point represents the same nonzero class.

## Depends on

- [Positive divisor representatives](divisor-support.md)

## Proof depends on

- [The complete 2-descent map is a homomorphism](../../../../rank/two-descent/descent-map-homomorphism.md)
- [The Kummer coordinates at two-torsion](../../../../rank/two-descent/descent-map-kummer.md)
- [The rational two-torsion](../../../../rank/two-descent/two-torsion.md)

## Sources

- [The translation and its Kummer pair](https://arxiv.org/html/2611.16130v2#S2.p11.1)
