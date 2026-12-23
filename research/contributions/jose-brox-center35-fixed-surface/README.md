# Fixed finite surface reductions over the Center 35 carrier

This note treats one fixed finite normalization in [Mass §5](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/center35_20261212/mass.md#5-sorting-the-projections), including cases created by later proper projections. It does not initialize the component list, handle geometric generic surfaces over the comparison parameter, or claim a returned height cut.

## Inputs and conclusions

The fixed base is $A=\operatorname{Res}_{\mathbf Q(\sqrt2)/\mathbf Q}E_1$, $E_1:Y^2=X^3+4\Gamma X$, $\Gamma=3(7-4\sqrt2)^2$. Fix a branch $(e,\tau)$ of parity and torsion. Its ample carrier divisor $Z$ is the sum of the four reduced zero-section fibres in each direction for the signed source $t$ constructed in the [merged #214](https://github.com/elliotglazer/diophantine-z-q/blob/222979ebd5e2516fa2f418a8b1de4ec349dcc26a/research/contributions/jose-brox-center35-carrier-height/README.md#fixed-inputs). The admissible base points are $a_n=[(n-e)/2]R_1$, $n\ne0$, of height $S=h_Z(a_n)$, with $R_1=\phi R$ as there. In this note we use only the fixed geometry and height from #214, not its conditional incidence estimate. The exact height estimate from [#193](https://github.com/elliotglazer/diophantine-z-q/pull/193) and the displayed source gives
$$
S\ge\log(51/4)n^2-(7/3)\log 2\ \ge\ 2n^2-3.
$$
Indeed, for $z=x([n]R+\tau)/\sqrt{\Gamma}$ one has $S=h(1-z^{-2})$, $|S-2h(z)|\le\log 2$, and the comparison in #193 between $h(z)$ and $2\widehat h([n]R+\tau)$ together with $h(z(R))=(\log51)/2$ gives the first inequality.

This $A$ is simple **over $\mathbf Q$**, not geometrically simple. The conjugate curves over $K$ have different reduction cardinalities 34 and 50 at the same good place over 41, by [#194](https://github.com/elliotglazer/diophantine-z-q/pull/194); hence they are not $K$-isogenous. A $\mathbf Q$-elliptic subgroup of $A$ would have at most one nonzero projection to the two conjugate factors over $K$, since two nonzero projections would both be isogenies. It would consequently be one factor, which is not preserved by conjugation.

Take a fixed geometrically integral $\mathbf Q$-defined surface component dominating $A$, given by a preceding projection-sorting step, with a dominant generically finite map to $A$. Let $f:X\to A$ be the normalization of $A$ in that component's function field. On the common dense open where the original component and this normalization agree, the points in question are rational points $x$ with $f(x)=a_n$ and a fixed rational function $a=F t$ on $X$ having nonzero finite value
$$
a(x)=W^2/(k_*\Lambda).
$$
Here $k_*=1$ in the alternate construction; a fixed nonzero rational $k_*$ causes no change off its support. Keep the complements of the common opens: they project into proper carrier sets. For non-rational geometric components, rational points lie in intersections with distinct conjugates of smaller dimension before the surface case. In the statements below, proper omitted subsets of models are always projected to $A$ and retained.

The conclusions are: the ramified case gives a constant bound on $S$ outside a proper cut under an effective empty-boundary height input; the étale case gives either $S=O(1+\log\Lambda)$ from one effective reduced-boundary input or an outright local exclusion. The varieties, divisors, tolerances and restrictions are fixed before choosing $\Lambda$.

## Ramified case

Let $Y$ be a smooth projective resolution of $X$ defined over $\mathbf Q$ and $g:Y\to A$ its projection. The pullback of a nonzero invariant volume form gives a nonzero canonical section in characteristic zero, so $\kappa(Y)\ge0$. If $\kappa(Y)=0$, its Albanese dimension is two (by dominance over $A$). [Kawamata, Theorem 1](https://numdam.org/item/CM_1981__43_2_253_0/) gives a geometric birational abelian model. The induced map from that model to $A$ extends and is a translation of an isogeny, hence finite étale in characteristic zero. It is the same finite normalization in the same function field, contradicting ramification.

If $\kappa(Y)=1$, resolve the pluricanonical map over $\mathbf Q$ and take Stein factorization. The general smooth geometric fibres are genus-one curves, by the [surface Iitaka fibration](https://www.cambridge.org/core/books/abs/complex-algebraic-surfaces/surfaces-with-k-1-and-elliptic-surfaces/C4B8F37EE4419FF4166C2ACE5EB0E704). Such a fibre is not contracted by the generically finite map to $A$, so its image is an elliptic translate. The pushforward fibre cycles are numerically equivalent by the projection formula and have square zero. Two distinct elliptic directions in an abelian surface meet positively, since their sum map onto the surface is finite surjective. Thus all general fibres give one common direction. The fibration and map were defined over $\mathbf Q$, so the common direction descends to an elliptic subgroup over $\mathbf Q$, a contradiction. Therefore $\kappa(Y)=2$ and $K_Y$ is big.

Choose $H=H_0+g^*Z$ with $H_0$ a fixed very ample divisor, and choose a positive integer $m$ and a nonzero section of $mK_Y-H$. Such a section exists by bigness and can be found over $\mathbf Q$ from the fixed algebraic input. Its effective zero divisor gives $h_H\le m h_K+C_1$ away from the zero locus. Use the fixed-field effective empty-boundary inequality with error $H$, tolerance $1/(2m)$, and returned cut and constant:
$$
h_K\le h_H/(2m)+C_2 .
$$
The result is $S\le h_H+O(1)\le 2(C_1+mC_2)+O(1)$ outside the proper cuts. This implication needs actual height constants and equations of a cut; the proof that $K$ is big does not produce either of them.

## Étale case

The geometric surface $X$ is abelian after choosing an origin: a connected finite étale cover of an abelian variety is geometrically an isogeny with a translation. The canonical line is trivial already over $\mathbf Q$, by pulling back the volume form on $A$. Let $B$ be the reduced divisor of components with odd order in $\operatorname{div}(a)$, including negative odd orders.

If $B=0$, write $\operatorname{div}(a)=2D_0$. The square-root algebra of a local unit section for the two-torsion line bundle $\mathcal O(D_0)$ is a finite étale cover, possibly split, agreeing generically with adjoining $\sqrt a$. Spread it out with a proper model outside a fixed finite set. Every rational $x$ extends over $\mathbf Z_\Lambda$ by properness, so its fibre of the spread-out cover is étale there. But $v_\Lambda(a(x))$ is odd for $\Lambda$ outside the support of $k_*$, giving a ramified quadratic generic fibre. This is impossible.

If $B\ne0$, it is ample. Over the algebraic closure, translate effective divisors to see that each curve has nonnegative self-intersection and has nonnegative intersection with $B$. If $B^2=0$, each component would have square zero and all distinct ones zero intersection. Adjunction and absence of rational curves show each component is a smooth genus-one elliptic translate. They have a common direction (distinct directions meet positively). Their images on $A$ then have a unique common elliptic direction determined by the rational cycle $f_*B$. It descends to $\mathbf Q$, impossible. Thus $B^2>0$. By the Hodge index theorem $B\cdot C>0$ for every irreducible curve $C$ (the class of a curve is not numerically zero); ampleness follows by Nakai–Moishezon. This proof does not choose a rational point or origin on $X$.

Resolve the whole support of $\operatorname{div}(a)$ by point blowups $\pi:\widetilde X\to X$, first blowing up its singular points and all intersections between distinct components, even already transverse odd–even intersections. Take the centers in full Galois orbits, and continue until the total transform is geometrically simple normal crossings. Retain the proper closed image of the exceptional support among the carrier cuts. Outside the exceptional support the original divisor then has at most one smooth component at a point; take models with this property outside a fixed set of primes. On the resolution let $B'$ be the strict transform of $B$ and $E_{\rm red}$ the sum of all exceptional components $E_i$. The reduced boundary $D=B'+E_{\rm red}$ is geometrically simple normal crossings. With the canonical divisor pulled back from the invariant volume form, write
$$
K_{\widetilde X}=\sum_i a_i E_i,\quad a_i\ge1,\qquad
\pi^*B=B'+\sum_i m_i E_i,\quad m_i\ge0.
$$
Each $a_i>0$ follows from the point-blowup formula and induction; $m_i$ is a Cartier pullback order. Let $\eta=\min(\{1/2\}\cup\{a_i/m_i:m_i>0\})>0$.

At a good prime where $E_{\rm red}$ is hit, the one truncated contribution of $D$ is at most the full exceptional order. At a prime avoiding $E_{\rm red}$, a hit in $B'$ lies on the smooth single-component locus of the original full support. Away from $\Lambda$ and fixed bad primes, its order is even, since $v_p(a(x))$ is even and that unique component has odd multiplicity. Hence that truncated contribution is at most half the full $B'$ order. At $\Lambda$ allow $\log\Lambda$. All omitted and archimedean local effective heights have fixed lower bounds. With good integral models and checked height comparisons this proves
$$
N_D^{(1)}\le h_{E_{\rm red}}+\tfrac12 h_{B'}+\log\Lambda+O(1).
$$
Apply once the effective reduced-boundary inequality on $(\widetilde X,D)$, using the big error $(f\pi)^*Z$, with its pullback height $S$. Cancel the exceptional boundary terms to get $h_K+\tfrac12h_{B'}\le\log\Lambda+\epsilon S+O(1)$. The divisor $K+\tfrac12B'-\eta\pi^*B$ is effective by the coefficient calculation, so
$$
\eta h_B(x)\le\log\Lambda+\epsilon S+O(1).
$$
A section of $mB-f^*Z$ for some $m>0$ exists by ampleness and gives $h_B(x)\ge(S-C_3)/m$ off its recorded zero locus. With $\epsilon=\eta/(2m)$ this yields $S\le (2m/\eta)(\log\Lambda+O(1))$. This replaces the separate empty-boundary call in this fixed odd-support case only. The coefficient $\eta$, not generally $1/2$, absorbs the full pullback multiplicities.

For $\Lambda\in[D_1,2D_1]$ this bounds the number of labels by $O(\sqrt{1+\log D_1})$. Each fixed label has a bounded-size finite fibre, and each eligible point gives at most one $\Lambda$ outside fixed support by the squareclass of $a(x)k_*$. This is the intended §5 sieve contribution, conditional on the actual constants and on retaining all proper cuts.

## From proper cuts to effective label tests is a separate input

A proper set projected to $A$ has dimension at most one. Non-rational conjugate curve components contribute rational points only at their intersections, and singular points can be handled as finite schemes. The normalization of a rational geometric curve component has genus at least two: genus zero gives no nonconstant map to an abelian variety, and genus one would give a nonzero homomorphism of its $\mathbf Q$-elliptic Jacobian to $A$. A separate effective empty-boundary output on each such normalization would give a finite height bound and a finite cut. For that call one can use the same generated canonical height on both sides and tolerance $1/2$; the canonical morphism has finite fibers and need not be an embedding. Arithmetic enumeration of those fibers over bounded rational projective coordinates, together with the finite schemes, would give explicit possible carrier points. The displayed inequality in $n$ and exact group arithmetic would then give a label list. This does not follow effectively from Mordell–Lang alone. Each input must be instantiated from actual returned equations. 

The initial carrier and plane–carrier cuts in [Coefficients §2](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/center35_20261212/coefficients.md#2-first-choose-all-exceptional-sets) are not supplied here. No actual cut, bound, or defining prime is computed. In particular this argument for fixed surfaces over a $\mathbf Q$-simple surface cannot replace the geometric generic analysis over a Stein curve, where the base has geometric elliptic directions.
