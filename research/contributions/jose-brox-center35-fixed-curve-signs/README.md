# Finite split-prime sign obstruction for a fixed curve list

This note proves that simultaneous split-prime signs exclude a **given finite list** of proper plane subsets for the alternate Center 35 carrier. It does not construct an exceptional list, certify the global height or lifting argument, or produce defining parameters.

Accepted inputs: [#191, local parity](../jose-brox-center35-local-parity/local-parity.md), [#192, auxiliary coefficient bounds and the squareclass map](../jose-brox-center35-coefficient-bounds/README.md), [#193, the carrier group](../jose-brox-center35-carrier-group/README.md), [#194, the split-prime class](../jose-brox-center35-split-primes/README.md), [#195, the separate inert class](../jose-brox-center35-inert-primes/README.md), and [#196, the split-prime packet bound](../jose-brox-center35-packet-size/README.md). The literal centering and contact rows are specified in [the pinned alternate transfer, §1](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/alternate_carrier_20261213/transfer.md#1-literal-rows-and-the-degenerate-fiber). Only their local use below is required; no global source functions on a carrier surface are assumed.

## Statement

Fix nonzero rational shifts $`\alpha_1,\alpha_2,\alpha_3`$, distinct with no two opposite, a nonzero $`k_*\in\mathbf Q`$, and a finite list of proper closed subsets of $`\mathbf P^2_{\overline{\mathbf Q}}`$. Use coordinates $`[X:F:G]`$, $`x=X/G`$, $`f=F/G`$ and
```math
 L_{i,\pm}=1+2\alpha_i x\pm f,\qquad
 \delta=\prod_{i=1}^{3}L_{i,+}L_{i,-}.
```
Work on $`Gf\delta\ne0`$, i.e. outside the line at infinity, the line $`F=0`$, and the six primary lines. We only consider surviving nondegenerate rational tuples of the alternate equations, with $`A,B,W,\lambda,\ell,N_i`$ nonzero. We prove that one can choose finitely many admissible split primes and nonzero residue classes of $`\Lambda`$ there such that, for $`\ell=k_*\Lambda`$, the plane points attached below to any such tuple avoid all the listed sets. This holds for **both** choices of square root, without a symmetry assumption on the list. We give the exact auxiliary-prime hypotheses first; the last section realizes them for the actual alternate coefficients. The list is an input, not a computed exceptional locus.

## Arithmetic obtained directly from the rows

Set $`K=\mathbf Q(\rho)`$, $`\rho^2=2`$, $`d=7-4\rho`$, $`\Gamma=3d^2`$, $`E:y^2=x^3-\Gamma x`$, $`R=(-1,-(12-7\rho))`$ and $`T=(0,0)`$. Write $`\mathrm{Nm}=\mathrm{Nm}_{K/\mathbf Q}`$. In the literal row $`D(D-W^2)=\Gamma\lambda^4`$, $`D,\lambda\in K^\times`$ and $`W\in\mathbf Q^\times`$. It gives a point
```math
 C=(D/\lambda^2,DW/\lambda^3)=[n]R+\tau,\qquad n\ne0,\quad \tau\in\{O,T\},
```
using #193. Both coordinates are nonzero, so $`C`$ is neither torsion point. The integer $`n`$ may be even or odd. The multiplicative abscissa squareclass from #192 takes $`R`$ to $`[-1]`$, $`T`$ to $`[-\Gamma]`$. Both representatives have square norm ($`1`$ and $`51^2`$, respectively). Thus $`Q=\mathrm{Nm}(D)=\mathrm{Nm}(\lambda)^2\mathrm{Nm}(x(C))`$ is a nonzero rational square. Choose **either** $`s\in\mathbf Q^\times`$ with $`s^2=Q`$; set
```math
  x=A/\ell,\qquad f=s/\ell,\qquad t=W^2/s,\qquad
  g(C)=1-\Gamma/x(C)^2.
```
Then $`g(C)=W^2/D`$ by the literal row, so
```math
             t^2=\mathrm{Nm}(g(C)),\qquad f=W^2/(\ell t).
```
Here $`t`$ is just a number at the given tuple.

The contact rows $`AP=(\ell^2-Q)/4`$, $`BN_3=\kappa_BN_1N_2`$, $`N_i=\alpha_i A+P/\alpha_i+\ell`$, give
```math
 4\alpha_i A N_i=(2\alpha_i A+\ell)^2-Q=\ell^2 L_{i,+}L_{i,-}.
```
Writing $`\chi=\kappa_B\alpha_1\alpha_2/\alpha_3`$, multiplication gives the exact identity
```math
            \frac{\chi\,\delta}{AB}
              =\left(\frac{8\alpha_1\alpha_2 A N_3}{\ell^3}\right)^2.
```
In particular $`v_q(\delta)\equiv v_q(AB)-v_q(\chi)\pmod2`$, including at poles and multiple contacts. Rescaling homogeneous coordinates changes the sum of orders of the six homogeneous forms by a multiple of six.

At each selected $`q`$ we require $`v_q(\ell)=0`$ and $`v_q(\chi)=1`$. Use the [literal matrix, comparison and five terminal equations of #191](../jose-brox-center35-local-parity/local-parity.md#an-all-depth-auxiliary-prime-parity-lemma), including $`+\mu W`$ in the second comparison. Require $`A,B,W,\mu,\gamma\ne0`$, $`v_q(\mu)=-1`$, $`v_q(C_0)\ge-2`$, $`v_q(\gamma)=0`$, and $`v_q(\eta)\ge0`$. At an odd good split prime where $`\Gamma`$ is a unit, both cyclic reduction groups of $`R`$ must have order divisible by four and unique element of order two equal to $`T`$ (#194). With the integral trace coefficients of #192 and its full nondegenerate literal field rows, #192 gives the four trace orders $`v_q(J),v_q(K_c),v_q(M),v_q(N)\ge\min(v_q(W),2v_q(W))`$. No trace is required to be nonzero. Now #191 gives $`v_q(AB)`$ even, so $`v_q(\delta)`$ is odd.

## Choose a field for the fixed list before choosing primes

Remove components contained in the excluded lines. At the remaining isolated points, singularities and component intersections that lie in the open chart, $`\delta`$ is a fixed nonzero algebraic value. Omit the finitely many rational primes at which such a value or its inverse is nonintegral. On each remaining geometric curve normalize projectively and use the pullbacks of the rational plane functions $`f,\delta`$. On these smooth proper curves mark the supports of both divisors, including poles and points above the boundary. Choose one finite Galois field $`L/\mathbf Q`$ containing $`K(i)`$ over which the curves, maps and individual marks are defined. At every mark with odd order of $`\delta`$ and even order $`2e`$ of $`f`$ (possibly zero or negative), take a uniformizer $`z`$ and adjoin a square root of the residue of $`f/z^{2e}`$. Enlarge $`L`$ to the Galois closure; changing $`z`$ changes this residue by a square. Enlarge the finite bad set to cover the fixed coefficients including $`k_*`$, bad reduction, vertical divisor components, collisions of marked sections, and nonunit leading constants. After inverting finitely many primes of $`L`$, spread out the smooth proper curves, the marked sections, and the functions. The finitely many sections are disjoint after deleting their intersections over the base. The difference between each function's divisor and the sum of its prescribed horizontal sections is vertical and disappears after omitting its finitely many supporting primes. At each section one can likewise spread out a local equation and a unit with the prescribed leading residue. In particular, a constant nonzero chart function has unit reduction off a finite set.

Apply #194 with this fixed field and the exclusions, and #196 to that admissible set. Obtain a finite set $`\mathcal Q`$ of distinct good primes splitting in $`L`$, with $`2^{|\mathcal Q|}>4M`$, where $`M`$ is the least common multiple of the two actual marked reduction orders over all the selected primes. In particular $`q\equiv1\bmod4`$ for each $`q\in\mathcal Q`$.

For a nonzero $`a\in\mathbf Q_q`$, write $`\operatorname{ac}_q(a)=q^{-v_q(a)}a\bmod q`$ and let $`\epsilon_q(a)`$ be its quadratic character. If a surviving point is on a listed curve, away from the finite points dealt with above, it lifts to the normalization. Because $`q`$ splits in $`L`$, choosing a place over $`q`$ puts this lift in $`\mathbf Q_q`$; properness gives its reduction on the smooth proper model. An odd valuation of $`\delta`$ forces a unique marked section of odd $`\delta`$-order through the reduction, with positive **odd** intersection multiplicity $`m`$ (the valuation is order times $`m`$). If $`v_q(f)`$ is even, the order of $`f`$ at that section is even as well, since $`v_q(f)=m\,\mathrm{ord}(f)`$; this also holds for order zero. The expression $`f=z^{2e}u`$ has $`\bar u`$ square by construction, so $`\epsilon_q(f)=+1`$. The argument uses angular components, not integrality of $`f`$. An isolated or singular point in the retained finite set cannot have odd $`\delta`$-valuation at any of the chosen primes.

## The local sign, including pole slots, depends on at most $`2M`$ choices

In a split slot use $`\bar C=[n]\bar R+\bar\tau`$. If $`\bar C\notin\{O,T\}`$, its abscissa is a unit and $`g(C)`$ has nonzero reduction: a zero would be one of the other points of order two, which is not in $`\langle\bar R\rangle`$. Put $`u_v=1-\bar\Gamma/x(\bar C)^2`$. If $`\bar C=O`$, put $`u_v=1`$ since $`x`$ has a pole at $`O`$. In either case $`v(g)=0`$.

If $`\bar C=T`$, put $`u_v=-1/\bar\Gamma`$. Translation gives $`x(C)=-\Gamma/x(C+T)`$. With $`z=-x/y`$ at $`C+T`$, the good integral model has $`x(C+T)=z^{-2}(1+O(z))`$ with leading coefficient one. Hence $`v(g)=-4v(z)`$ and $`\operatorname{ac}_q(g)`$ differs from $`u_v`$ by a fourth power. This requires no bound on the depth. Neither $`C=T`$ nor $`C=O`$ holds as a point in $`E(K)`$.

Let $`u_q`$ be the product of the two $`u_v`$ in $`\mathbf F_q^\times`$. As $`t^2`$ is the product of the two $`g(C)`$ values, $`v_q(t)`$ is even, hence so is $`v_q(f)`$. Also $`\operatorname{ac}_q(t)^2`$ is $`u_q`$ times a fourth power. For every occurring center $`u_q`$ is therefore a square and
```math
                   \epsilon_q(t)=u_q^{(q-1)/4}\in\{+1,-1\}.
```
Indeed raising $`\operatorname{ac}_q(t)^2`$ to $`(q-1)/4`$ kills any fourth power multiplier and gives its square root's quadratic character. This is invariant under either choice of $`s`$ because $`-1`$ is a square at $`q`$.

All $`u_q`$ depend only on $`n\bmod M`$ and $`\tau`$; allow every residue, including zero and all even residues, and both translations. Thus at most $`2M`$ simultaneous sign vectors occur. One can enumerate a superset by looping over these $`2M`$ choices, omitting a choice for which a computed $`u_q`$ is nonsquare. As $`2^{|\mathcal Q|}>4M`$, choose a vector of signs not attained. Prescribe this vector as $`\epsilon_q(\ell)`$. For $`\ell=k_*\Lambda`$ this prescribes $`\epsilon_q(\Lambda)`$ after multiplication by the known $`\epsilon_q(k_*)`$. Each sign is realized by a nonzero residue at each odd $`q`$, and the Chinese remainder theorem combines one residue per site. Existing conditions at these sites must be compatible, not concatenated by the CRT. Any point on the fixed list would have $`\epsilon_q(f)=+1`$ at every selected site, whence $`\epsilon_q(\ell)=\epsilon_q(t)`$ by $`f=W^2/(\ell t)`$, contradicting the choice. This proves exclusion for either plane point.

## Actual coefficient interface and limits

For the alternate construction take $`(\alpha_1,\alpha_2,\alpha_3)=(1,3,7)`$, trace coefficients $`\alpha=\beta=\theta=-1`$, $`\eta=2`$, $`\gamma=7^{10}/(1+120\cdot7^{10})`$, and $`k_*=1`$. Omit primes through 7, the prime 17, and the supports of the fixed coefficients and of $`\gamma,\gamma\pm1`$. After fixing $`\mathcal Q`$ and its sign classes, #195 supplies a positive-density set of eligible inert primes $`\Lambda`$ with those residues; the inert division field and the split-packet cyclotomic field have disjoint finite ramification. The inert site is distinct from $`\mathcal Q`$ and can avoid the fixed exclusions. Let
```math
 Q_*=\prod_{q\in\mathcal Q}q,\quad
 \ell=\Lambda,\quad \chi=Q_*/\Lambda,\quad
 \kappa_B=7\chi/3,\quad\mu=(\Lambda Q_*)^{-1}.
```
For $`c_i=\alpha_i+1+1/(4\alpha_i)`$ choose
```math
 A_0=\ell,\quad B_0=\kappa_B\ell c_1c_2/c_3,\quad
 T_{g,0}=\gamma^2 A_0^2/B_0,\quad C_0=-\mu A_0(B_0+T_{g,0}).
```
All $`c_i`$ are units at the selected primes: they equal $`9/4,49/12,225/28`$. At each selected $`q`$ this gives $`v_q(\ell)=0`$, $`v_q(\chi)=1`$, $`v_q(\mu)=-1`$, $`v_q(B_0)=1`$, $`v_q(T_{g,0})=-1`$ and $`v_q(C_0)=-2`$. The auxiliary integer $`c`$ and factor $`\Theta_0`$ of the earlier centered construction are not used.

No explicit defining parameter pair or integer-lifting witness is produced. The local coefficient construction above is not a proof that a complete global choice passes the later rejection tests. In particular, proving the height estimates still requires **rational functions on the four global carrier branches with their divisors**, not merely the numerical square root at each tuple. Effective production of the exceptional list, the global height hypotheses and comparison, termination of the later coefficient search, and lifting every integer remain independent obligations.

## Finite reproducibility checks

Run the package checker with the Python standard library:

~~~sh
/usr/bin/python3 -B check_all.py
~~~

The checker verifies the exact marked reductions at 1249 and 1801, including the two mixed slots at 1801 for $`n=26`$, $`\tau=O`$. Their angular representatives are $`293`$ and $`1654`$; the product is $`153=823^2\bmod1801`$, and $`153^{450}\equiv-1\bmod1801`$. The checker also enumerates all $`6240`$ paired labels for those **two sample sites**, tests the contact identity on 54 rational fixtures, and checks the auxiliary valuation arithmetic at the two sample sites. In fact all four possible simultaneous sign vectors occur for this short sample packet; it does not meet the size bound in the proof. Neither the finite enumeration nor the rational fixtures replace the counting, the curve argument, the auxiliary-prime existence theorem, or the all-depth valuation proof.
