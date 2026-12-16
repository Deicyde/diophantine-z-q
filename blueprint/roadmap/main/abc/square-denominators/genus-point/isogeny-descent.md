# The isogeny sends the doubled genus point into the anti-invariant group

In the genus-point setting, take the two-isogeny
$\varphi:A\to E_1$ with kernel $\{O,(0,0)\}$. Then
$\varphi(2P(D))\in E_1(K_D)^-$. If $P(D)$ has infinite order,
so does $\varphi(2P(D))$.

**Proof sketch.** For $\sigma\in\operatorname{Gal}(H_D'/\mathbb Q)$
let $\epsilon_\sigma$ be its quadratic character on $K_D$. The
tensor statement makes $\sigma P(D)-\epsilon_\sigma P(D)$ torsion.
Its double is killed by $1+[i]$ by the torsion bound. The kernel
of $1+[i]$ is $\{O,(0,0)\}$, the kernel of $\varphi$. Thus the
isogeny image of $2P(D)$ is fixed over $K_D$ and anti-invariant
under the nontrivial automorphism of $K_D$. Doubling and a
homomorphism with finite kernel preserve infinite order.

## Depends on

- [The TYZ genus-point setting](setting.md)
- [The two-isogeny from $y^2=x^3+4x$ to $E_1$](../../../../model/descent/kummer-map.md)

## Proof depends on

- [The tensor-valued location](tensor-location.md)
- [The torsion bound in the genus-point field](torsion-bound.md)
- [The two-isogeny is a homomorphism](../../../../rank/mordell-weil/isogeny-homomorphism.md)

## Sources

- [The anti-invariant isogeny image of the doubled genus point](https://arxiv.org/html/2611.16130v2#S2.p18.3)
- [Tian–Yuan–Zhang Theorem 3.5, opening assertion, and Lemma 3.18](https://arxiv.org/abs/1411.4728v1)
