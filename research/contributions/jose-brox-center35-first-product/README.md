# Center 35: small labels off the first product exceptional set

Fix any one of the four branches of the alternate Center 35 carrier. This note derives the small-label entry bounds of Mass §4 from a single assumed height estimate on the fixed plane–carrier product, without invoking the separate overlap estimate on the carrier. The deduction applies only outside the product estimate’s proper exceptional set. It does not compute that set or give an estimate on its components. Comparisons: [pinned Mass §§1, 3, 4](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/center35_20261212/mass.md), [pinned alternate transfer §§2–4](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/alternate_carrier_20261213/transfer.md), [merged #214, fixed carrier](https://github.com/elliotglazer/diophantine-z-q/blob/222979ebd5e2516fa2f418a8b1de4ec349dcc26a/research/contributions/jose-brox-center35-carrier-height/README.md#fixed-inputs), [merged #200, contact and coefficients](https://github.com/elliotglazer/diophantine-z-q/blob/3f7a940e9f574f073db56147ed87a20381929915/research/contributions/jose-brox-center35-fixed-curve-signs/README.md#actual-coefficient-interface).

## 1. Named local inputs and the fixed product

Fix one of the four branches $(e,\tau)$ of merged #214, with $A=\operatorname{Res}_{K/\mathbf Q}E_1$, $K=\mathbf Q(\rho)$, $\rho^2=2$, $d=7-4\rho$, and $E_1:Y^2=X^3+4\Gamma X$, $\Gamma=3d^2$. Write $H\mapsto C=\psi H+[e]R+\tau$ on a slot, and let $t$ be the fixed signed source. The carrier point for nonzero $n\equiv e\pmod2$ is $a_n=[(n-e)/2]R_1$. As in #214, $\operatorname{div}(t)=Z-2P$, each slot has four simple zero fibres and two reduced pole fibres, and the opposite-direction crossings are transverse. The branch height is the chosen absolute Segre height $S=h_Z$ of the two slot functions, and $h(t(a_n))\le S$ with $S\ge2n^2-3$ by the merged #193 height comparison. These facts do not assume the height return of #214.

Consider a nondegenerate literal tuple, on the usual open where $W\lambda\ne0$, $x=A_c/\ell$, $F=W^2/(\Lambda t)$, and $[x:F:1]$ is the plane point (alternate $\ell=\Lambda$). Here $A_c$ is the rational contact factor, not the carrier surface. The separate local inputs are exactly:
1. At the eligible good inert prime $\Lambda$, $v_\Lambda(t)$ is zero or is even and at most $-4$. The inert terminal comparison/parity gate gives $v_\Lambda(A_c B)$ even. The literal contact identity $\chi\prod_{i,\sigma}(1+2\alpha_i x-\sigma F)/(A_c B)=(8\alpha_1\alpha_2 A_c N_3/\ell^3)^2$, with $v_\Lambda(\chi)=-1$, makes the total six **primary orders** odd. Replacing $[x:F:1]$ by primitive integral homogeneous coordinates adds a multiple of six to their sum. The product relation also gives $v_\Lambda(F)$ odd, hence $H_s=h([x:F:1])\ge h(F)\ge\log\Lambda$. These gates are local premises of this proposition, not consequences of the product estimate.
2. At each ordinary good prime outside the fixed coefficient/model support and $\Lambda$, use the alternate ordinary comparison of transfer §3: if $W,F$ are units, the carrier misses $Z+P$, and there is an isolated odd primary contact in the affine plane away from the triple configurations, then $W\equiv n\bmod p$ for the signed label. Here only the simple-primary case of this stated local input is used; the alternate form includes a reduction of the center to O when $t$ is a unit. No simultaneous-incidence height bound is a premise.

The good inert odd order excludes the finite nonzero rational collision values of $F$ (the fixed units $\pm1$ and $\pm(\alpha_i-\alpha_j)/(\alpha_i+\alpha_j)$). Consequently $A_c\ne0$, and the six contact roots are nonzero and distinct. If a primary held identically on this tuple, it would force just one vanishing $N_i$ by the contact square identities, contradicting $B N_3=\kappa_B N_1N_2$ with $B\ne0$. So the rational tuple lies outside the actual boundary, exceptional centres and the line $x=0$ in characteristic zero.

## 2. Plane blowups and full marker table

Use homogeneous $[X:F:G]$, $N=(F=0)$, $I=(G=0)$, and six primaries
$$
D_{i,\sigma}=(G+2\alpha_i X-\sigma F=0),\qquad
(\alpha_1,\alpha_2,\alpha_3)=(1,3,7),\quad \sigma=\pm1.
$$
There are exactly five triple points of these eight lines:
$$
P_\sigma=[0:\sigma:1],\qquad Q_i=[-1/(2\alpha_i):0:1].
$$
Two same-sign primaries meet at $P_\sigma$, and no opposite sign goes through that point (the value there is 2). Thus three primaries can coincide only at these same-sign points. At $F=0$ both signs for one index and no others meet at $Q_i$. At $G=0$ the six signed slopes $F/X=2\sigma\alpha_i$ are distinct, and $N\cap I=[1:0:0]$ is not primary. These checks persist when $2$, all $\alpha_i$, and all nonzero $\alpha_i\pm\alpha_j$ are units (in particular outside 2,3,5,7).

First blow up these five points. Mark the strict transforms of the eight lines and the three exceptional curves over $Q_i$; leave the two exceptional curves over $P_\pm$ unmarked. For each $P_\sigma$ the three strict primaries of sign $\sigma$ meet that unmarked exceptional in three distinct transverse directions, each on exactly one marked component. Blow up these six intersections as well, and let $E_0$ be their reduced exceptional sum. Call the result $X_s$, blowdown $f:X_s\to\mathbf P^2$, and let $D_s$ be the full inverse image of the *first* marked boundary. It is reduced geometrically SNC: all earlier triples have been separated, and each of the six new centres was on just one marked component, giving multiplicity one there. Locally at the first exceptional, the primary and exceptional are transverse in a standard point-blowup chart, so after the second blowup the strict primary and strict unmarked exceptional are disjoint. The line $x=0$ has a different tangent direction from the primaries at either $P_\sigma$ and misses all $Q_i$.

Write $\mathcal H=f^*O_{\mathbf P^2}(1)$ and $L_x$ for the pullback from the first surface of the strict transform of $x=0$. On the first surface the boundary is $8\mathcal H-3E_+-3E_- -2\sum E_{Q_i}$ and $K=-3\mathcal H+E_++E_-+\sum E_{Q_i}$. Hence after the six further blowups,
$$
2K_{X_s}+D_s=\mathcal H+L_x+2E_0
$$
as divisor classes. This also follows by $2K+D=\mathcal H+L_x$ on the first surface and the fact that the second boundary is the full Cartier pullback.

Full plane markers, coefficients on $X_s$ (strict except $E_0$ denotes its reduced sum):

| Component | Marked in $D_s$ | Coefficient in $\operatorname{div}(F/G)$ | Coefficient in full pullback of the six-primary sum |
|---|---:|---:|---:|
| $N$ | yes | +1 | 0 |
| $I$ | yes | −1 | 0 |
| primary strict | yes | 0 | 1 |
| exceptional over $Q_i$ | yes | +1 | 2 |
| exceptional over $P_\pm$ | no | 0 | 3 |
| a component of $E_0$ | yes | 0 | 4 |

For the source column only $N$ and $I$ contribute before blowup; $N$ passes through each $Q_i$ and neither source passes through $P_\pm$. At a second centre the total primary multiplicity is $1+3=4$, and the source multiplicity is zero. Importantly, each of the three **source** types $N,I,E_{Q_i}$ is disjoint from the unmarked $E_\pm$, both geometrically and after good reduction. The table is for the full pullbacks, not just the names of components.

## 3. Generated fixed big error line with explicit absolute height

On the slot write $s=y/x$ and use the fixed $U_e$ from the chord formulas in merged #214. Over $K$ choose the morphism $E_1\to\mathbf P^1$ given by $[b_\tau:1]$, where $b_O=s(C)/U_e$ and $b_T=s(C)U_e/d$. This replaces the slot source in the torsion branch by its product with $\sqrt3$ and leaves all zero/pole divisors unchanged. The ratio extends to a regular projective morphism at poles and zeros since the slot curve is smooth proper. Its pullback line bundle is the zero-fibre bundle, with the zero-numerator section cutting the zero divisor. Each slot morphism has degree four.

Over the splitting field of $K$, write the two slot projective pairs as $[u_1:v_1],[u_2:v_2]$ and take the tensor components $c_{00}=u_1u_2,\ c_{01}=u_1v_2,\ c_{10}=v_1u_2,\ c_{11}=v_1v_2$. The semilinear Galois action fixes the diagonal sections and exchanges $c_{01},c_{10}$. The following invariant sections descend to $\mathbf Q$:
$$
c_{00},\quad c_{01}+c_{10},\quad\rho(c_{01}-c_{10}),\quad c_{11}.
$$
In coordinates $(c_{00},M,D,c_{11})$ the inverse is $c_{01}=(M+D/\rho)/2$, $c_{10}=(M-D/\rho)/2$ with the two diagonal entries unchanged. Thus the fixed linear transformation is invertible over $K$ and generation descends. The invariant first section cuts the sum Z, so the descended line bundle is exactly $O_A(Z)$. In its chosen coordinates $(c_{00},M,D,c_{11})$ the image is the descended Segre quadric $M^2-D^2/2=4c_{00}c_{11}$. The map is geometrically the product of the two degree-four maps followed by the Segre embedding, so it is finite onto its image.

Use the product $X_s\times A$, with error line
$$
\mathcal L=\operatorname{pr}_{X_s}^*f^*O_{\mathbf P^2}(1)
               \otimes \operatorname{pr}_{A}^*O_A(Z).
$$
The twelve products of the three original homogeneous plane coordinates pulled back by $f$ with the four invariant carrier sections generate $\mathcal L$ over $\mathbf Q$. Their map is generically finite onto the Segre of $\mathbf P^2$ and the descended carrier quadric, of dimension four, so this is the pullback of an ample bundle under a generically finite morphism and is **big**. It need not be ample on the exceptional plane curves, and no ampleness on $X_s\times A$ is claimed.

At every place the max norm of those twelve products is the product of the two max norms. Thus $h_{\mathcal L}=H_s+h_{\rm desc}(a_n)$ exactly for the generated presentation just given. Before descent and before the $\sqrt3$ rescaling, the raw carrier Segre height is exactly S. The rescaling in both slots changes it by at most $2h(\sqrt3)=\log3$, even with nonrational slot values. For the descent basis, at $p\ne2$ the fixed linear change and its inverse have integral coefficients (using $1/2$ and $1/(2\rho)$ in the inverse), hence are norm isometries after base change. At a normalized 2-adic place the forward norm is ≤1 and the inverse ≤$2^{3/2}$; at each real/complex place the forward sup norm is ≤$2\sqrt2$ and inverse ≤1. Summing absolute normalized weights gives the conservative uniform bound
$$
|h_{\mathcal L}-(H_s+S)|\le 3\log2+\log3 .
$$
This explicit comparison remains valid for all primes and labels. No placewise height approximation depends on $\Lambda$.

## 4. The fixed height operation and what an isolated hit means

Set $\mathscr D=\operatorname{pr}_{X_s}^*D_s+\operatorname{pr}_A^*(Z+P)$. It is a geometrically reduced SNC divisor on the smooth proper fixed product; this argument deliberately does **not** include the optional identity fibres U from #214. Assume that for the specified product, boundary and big error presentation $\mathcal L$ the fixed-field reduced-boundary operation supplies a proper closed cut $\mathscr E$ and a constant with
$$
h_{K}+h_{\mathscr D}\le N^{(1)}_{\mathscr D}+\delta_0 h_{\mathcal L}+C_{\rm out}
$$
for its rational points off the cut and away from the divisor, with compatible chosen heights and certified fixed comparison bounds. No asserted Vojta output or general encoding follows from the height/polarization construction itself. Product dimension is four. The $A$ canonical bundle is trivial. At a good rational place take the total full Cartier order $j\ge0$ of $\mathscr D$: the truncated count is $\mathbf 1_{j>0}\log p$ once, not once per slot. After doubling and subtracting full boundary height, the local signed term is $(2\mathbf1_{j>0}-j)\log p$. Only $j=1$ can contribute positively. In particular any simultaneous carrier incidence already has $j\ge2$, whatever its depth.

At a good ordinary $p\ne\Lambda$ the complete list of positive possibilities is checked as follows:
- A sole carrier Z hit of order one gives $v_p(t)=1$ since P is absent, while no source marker means $v_p(F/G)=0$ by the table. The parity of $W^2=F\Lambda t$ contradicts this.
- A sole source hit has $v_p(F/G)=1$ or −1 and $v_p(t)=0$ since both carrier markers are absent. Again parity contradicts this.
- A sole carrier P hit is bounded by that full P local height; a sole $E_0$ hit is bounded by its full height. Finite-place sums of these contacts are at most the corresponding *global* effective heights up to fixed bad/arch constants.
- The remaining sole strict-primary hit cannot lie above $P_\pm$: the strict primary misses their unmarked exceptional, and the $E_0$ components are marked. It cannot lie above $Q_i$ or over either source because their transforms are marked. It is thus a simple primary on the original affine chart, outside both kinds of triple points and all other primaries, with $F,t$ and therefore W units. The ordinary unit comparison gives $W\equiv n\bmod p$. These primes' weight is $\mathcal R$, bounded by the logarithm of the absolute reduced numerator of $W-n$ (nonzero), and hence by $V+\log(1+|n|)$, $V=h(W)$.
- At $\Lambda$ itself, $v_\Lambda(F)$ odd requires at least one source marker. If j=1 it is the only marked contact and has order one. It cannot share the unmarked exceptional $E_\pm$, and its **full primary multiplicity** is zero or two by the table, contradicting the odd primitive primary sum. Hence $j\ge2$ there. This holds also when the local source t is polar; $\Lambda$ is **not** added to the omitted list.

At all omitted/bad/arch places the effective local height functions used for the boundary and charges have fixed lower bounds in the chosen models, away from their support. Thus their removal in this upper estimate changes constants by fixed amounts, not by discarding whatever large order the tuple happens to have.

## 5. Why the omission constants stay fixed after the split packet

Choose a fixed model/comparison set $\Sigma_0$ before $\Lambda$ and, for the product operation, before learning the auxiliary split packet. It contains the plane bad reductions checked above, branch/model bad primes and fixed primes of the ordinary comparison (including those where $[2]R$ is formal). Keep $\Lambda$ outside all these sets. Once the finite split primes $q$ are chosen, write $U=\prod q$, enlarge the omission set by them and by the supports of the resulting **fixed** coefficient constants. For a reduced absolute truncated sum on rational points, enlarging from $\Sigma_0$ to this fixed $\Sigma_1$ costs at most $\sum_{p\in\Sigma_1\setminus\Sigma_0}\log p$ before doubling. The same product cut still works; local mark orders at the newly omitted primes may be arbitrarily large without changing this bound. Fixed arch/bad comparison constants also remain independent of $\Lambda$, since they were comparisons for the fixed model and presentations.

Explicitly the alternate prescriptions yield
$$
\ell=\Lambda,\quad\chi=U/\Lambda,\quad\mu=(U\Lambda)^{-1},\quad
B_0=B_*=(7/3)U c_1c_2/c_3,\qquad
C_0=-B_*/U-\gamma^2\Lambda^2/(U B_*).
$$
Thus $B_*$ and every denominator in the last expression are fixed after U. Include the support of $\gamma,\gamma\pm1,c_i,B_*$ and other fixed rational coefficients. Outside $\Sigma_1\cup\{\Lambda\}$ the ordinary proof sees $\ell,\chi,\gamma,\mu,2$ as units and **only needs $C_0$ integral**. In the ordinary unit comparison (transfer §3) the corrections $\mu^3W^4+C_0$ and $\mu W$ are integral while the contact term has strict negative order when the contact parity is odd; a cancellation making $C_0$ zero modulo a prime cannot hurt. One must not omit the changing prime support of the numerator of $C_0$, or that of t, F or W, merely by calling it a coefficient support. The models, bounds for omitted-place heights, and $\Sigma_1$ remain fixed as eligible $\Lambda$ varies.

## 6. Consequence on the complement, with the constants that enter §4

Subtract the full boundary after doubling. The right side is at most $\mathcal R+h_P+h_{E_0}+C$ by the local list; the left side is $H_s+h_{L_x}+2h_{E_0}+S+h_P$ up to bounded fixed comparisons, by the plane canonical identity and trivial carrier canonical class. Cancel the charges and use the lower bounds for the remaining effective heights. With $T=H_s+S$, $\delta_0=\epsilon/2$ and the fixed error height comparison, we obtain
$$
T\le\mathcal R+\epsilon T+C .
$$
The archived (4) uses a separate carrier input to absorb S into its error; here S is intentionally kept in T. For $W\ne n$, use $S\ge2n^2-3$ to absorb $\log(1+|n|)\le\epsilon S+C_\epsilon$. Together with the elementary product bound $2V=h(F\Lambda t)\le H+S+\log\Lambda\le T+\log\Lambda$, this gives
$$
V\ge(1-2\epsilon)T-C_1,\quad
\mathcal R\ge(1-\epsilon)T-C_2,\quad
(1-4\epsilon)T\le\log\Lambda+C_3.
$$
As $H_s\ge H\ge\log\Lambda$ and $S\ge0$, for $0<\epsilon<1/8$ this implies
$$
S\le8\epsilon\log\Lambda+C_4,\qquad
\log\Lambda\le H\le H_s\le(1+8\epsilon)\log\Lambda+C_4,
$$
and $(1-2\epsilon)\log\Lambda-C_5\le V,\mathcal R$, $V\le(1+4\epsilon)\log\Lambda+C_6$, $h(t)\le S$. On $\Lambda\in[D_1,2D_1]$ replacing $\log\Lambda$ by $\log D_1$ changes fixed constants only. Taking $\epsilon\le10^{-2}\delta/100$ for the archived $\delta=10^{-5}$ leaves strict slack for the original §4 entry inequalities, in particular $S\le 10^{-2}\delta H_s+O(1)$ and $H_s\le\mathcal R+\epsilon H_s+O(1)$.

At large $\Lambda$, $v_\Lambda(t)\le-4$ would give $h(t)\ge4\log\Lambda$, contradictory. Thus t is a $\Lambda$-unit. The odd $v_\Lambda(F)$ is ±1 by the bound on H. If it is −1, multiplying F by $\Lambda t$ cancels an entire factor $\Lambda$ between the reduced denominator of F and numerator of $\Lambda t$, so $2V\le H+h(\Lambda t)-\log\Lambda\le H+S\le T$. This contradicts the lower bound for V when $\epsilon<1/12$ and $\Lambda$ is large. Thus $v_\Lambda(F)=v_\Lambda(W)=1$, supplying the remaining §4 local-sign entry. The determinant sieve proper is not independently reproved here.

This covers **only the complement** of the actual first product cut. No overlap bound for J, global effective list, or parameter choice follows. The common-component and full incidence-height requirements in §§6–8 lie on moving components inside that product cut and are not this local $j=1$ count. The fixed-label plane call, finite normalizations of §5 and the moving relative-cover cases remain separate.
