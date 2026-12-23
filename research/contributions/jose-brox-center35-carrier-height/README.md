# One carrier height input for simple primes and simultaneous incidences

This note gives a conditional height implication for the four alternate Center 35 branches. It replaces two uses on the fixed carrier, not any of the surface or threefold calls that follow. It does not construct an exceptional cut or defining parameters.

## Fixed inputs

Let $`K=\mathbf Q(\rho)`$, $`\rho^2=2`$, $`d=7-4\rho`$, and $`\Gamma=3d^2`$. Use
```math
E:y^2=x^3-\Gamma x,\quad E_1:Y^2=X^3+4\Gamma X,\quad
R=(-1,-(12-7\rho)),\quad T=(0,0).
```
Let $`\phi:E\to E_1`$ be the two-isogeny with $`(x,y)\mapsto(x-\Gamma/x,y(1+\Gamma/x^2))`$ on its affine domain, and let $`\psi`$ be its dual, so $`\psi\phi=[2]`$. Put $`R_1=\phi R`$ and $`A=\operatorname{Res}_{K/\mathbf Q} E_1`$. Fix one of the four branches $`(e,\tau)\in\{0,1\}\times\{O,T\}`$. In each geometric slot use $`c(H)=\psi H+[e]R+\tau`$, with the conjugate map on the other slot. These are fixed finite étale maps of degree two.

In each slot mark the four points in $`c^{-1}\{(\sqrt\Gamma,0),(-\sqrt\Gamma,0)\}`$ and the two points in $`c^{-1}(T)`$. Write $`Z`$ and $`P`$ for the sums of the corresponding fibres in both slots. If simultaneous incidences with a reduction of $`C`$ to the identity are to be charged, include the fibres over the two further points in $`c^{-1}(O)`$ in each slot, with sum $`U`$; otherwise $`U=0`$. Put $`D=Z+P+U`$. All these divisors are defined over $`\mathbf Q`$, since interchanging the slots preserves the sums. Each direction consists of distinct fibres; two fibres in different directions meet transversely. Thus $`D`$ is reduced and geometrically has simple normal crossings. $`Z`$ is ample: its split line bundle is the product of positive-degree line bundles on the two elliptic curves. Points $`a_n=[(n-e)/2]R_1`$ with $`n\ne0`$, $`n\equiv e\pmod2`$, are outside $`D`$ in characteristic zero, since their centers $`[n]R+\tau`$ are not torsion by [#193](https://github.com/elliotglazer/diophantine-z-q/pull/193).

For attribution and comparison with the full literal system see the [alternate carrier, §6](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/alternate_carrier_20261213/gamma_minus_deck_20261212.md#6-the-four-source-functions). Here is a direct identity supplying the signed-source input used below. Write $`\theta=-1`$, $`b=12-7\rho`$, $`s=y/x`$ on $`E`$, and $`\sigma=Y/X`$, $`q=X-4\Gamma/X`$ on $`E_1`$. Then $`q^2=\sigma^4-16\Gamma`$, $`b^2=\theta-\Gamma/\theta`$, and the dual has coordinates $`(\sigma^2/4,\sigma q/8)`$ on this chart. Put
```math
U_0=\sigma/2,\qquad U_1=(q-2b\sigma)/(\sigma^2-4\theta).
```
For $`C_*=\psi H+[e]R`$, one has $`x(C_*)=(-1)^e U_e^2`$. For $`e=0`$ this is the dual formula. For $`e=1`$ the chord of $`\psi H`$ and $`R=(\theta,\theta b)`$ has slope $`(\sigma q-8\theta b)/(2(\sigma^2-4\theta))`$. Four times the difference between the chord formula for $`x(C_*)`$ and $`\theta U_1^2`$, after multiplication by $`(\sigma^2-4\theta)^2`$, is
```math
(\sigma^2-4\theta)\bigl(q^2-(\sigma^2+4\theta)(\sigma^2-4\theta)-16\theta b^2\bigr)=0.
```
This proves the equality in the function field, so it remains valid at all defined specializations. For $`C=c(H)`$ let the slot source be $`B=s(C)/U_e`$ if $`\tau=O`$ or $`B=s(C)U_e/(\sqrt3 d)`$ if $`\tau=T`$. The identities $`s(C)^2=x(C)(1-\Gamma/x(C)^2)`$ and $`x(C_*+T)=-\Gamma/x(C_*)`$ show that $`B^2=(-1)^e(1-\Gamma/x(C)^2)`$ or $`(-1)^{e+1}(1-\Gamma/x(C)^2)`$, respectively. Define $`t`$ to be the product of the two slot functions, conjugating the $`K`$ coefficients and choosing the same $`\sqrt3`$ in the two denominators. This product is rational over $`\mathbf Q`$: in the torsion branch the two denominators have product $`3d\bar d=51`$, and in either branch the numerator/interchanged factors are fixed by descent. At the actual carrier points this is the archived signed function, with $`t^2=\operatorname{Nm}_{K/\mathbf Q}(1-\Gamma/x([n]R+\tau)^2)`$. The proof uses the actual rational function on $`A`$, not a pointwise square-root choice. The function $`1-\Gamma/x^2`$ has double zeros at $`(\pm\sqrt\Gamma,0)`$ and a pole of order four at $`T`$; it is a unit at $`O`$. The order claims follow using $`y`$ as parameter at the nonzero two-torsion points and at $`T`$, and the ordinary pole of $`x`$ at $`O`$. Étaleness of $`c`$ preserves these orders. The actual source therefore satisfies
```math
\operatorname{div}(t)=Z-2P.
```
One may use $`S=h_Z`$ from the product of the two degree-four maps to $`\mathbf P^1`$ given by the slot sources and their Segre presentation. At a rational $`a_n`$, $`S=h(1-\Gamma/x([n]R+\tau)^2)`$ and $`h(t(a_n))\le S`$ by the product height inequality. This specifies the error height independently of the auxiliary prime. The logarithmic boundary line bundle is generated: over the splitting field the two factor divisors have degree at least six and are base point free by genus-one Riemann–Roch. Generation descends under field extension. This does not certify any particular encoding or effective operation.

## The single conditional input

With compatible chosen height presentations, suppose the fixed-field effective reduced-boundary operation on $`(A,D)`$, with big error $`Z`$, returns a proper closed cut and a constant $`C_\epsilon`$ such that off the cut
```math
h_D-N_D^{(1)}\le \epsilon S+C_\epsilon .
```
Here $`K_A`$ is trivial, with a fixed invariant volume form. This is the one height estimate being assumed, not obtained in this note. Work with good compatible models away from a fixed finite set $`\Sigma`$, so $`N_B^{(1)}=\sum_{p\notin\Sigma}\mathbf1_{\operatorname{ord}_p B>0}\log p`$ for each of the reduced divisors $`B`$ under discussion. Dropping finitely many places from the returned truncated count changes the additive constant by at most their log norms. For bad and archimedean places retain the full heights: local functions for fixed effective divisors are bounded below off their support, and fixed height comparisons contribute computable additive constants when the fixed presentations and comparisons are supplied.

## First consequence: weight of simple positive primes

At a good prime write $`z,b,u`$ for the respective nonnegative local orders of $`Z,P,U`$ and $`j=z+b+u`$. Then $`v_p(t)=z-2b`$, by spreading out the rational Cartier divisor identity. This uses one contact order at the rational prime, including at a nonsplit prime; after compatible unramified base change the same orders on the two slots add to it. The elementary inequality
```math
\mathbf1_{z>0}-\mathbf1_{z=1,\ b=0}\le j-\mathbf1_{j>0}
```
holds: a lost $`Z`$ hit either has $`z\ge2`$ or has $`z=1,\ b>0`$, both forcing $`j\ge2`$. Also
```math
h_Z-N_Z^{(1)}\le h_D-N_D^{(1)}+O(1).
```
Indeed $`N_D^{(1)}-N_Z^{(1)}`$ counts the good hits in $`D-Z`$ that missed $`Z`$, at most the sum of their full local orders; the latter is at most $`h_{D-Z}+O(1)`$ by the fixed lower bounds at the omitted and archimedean places. Summing the first inequality and using both estimates gives
```math
\sum_{p\notin\Sigma,\ v_p(t)=1}\log p\ \ge\ (1-2\epsilon)S-O_{\epsilon}(1).
```
No loss $`\log\Lambda`$ is charged if the separate alternate inert-site result supplies $`v_\Lambda(t)=0`$ or $`v_\Lambda(t)\le-4`$; in that case $`\Lambda`$ is already absent from this sum. The exact height $`h(t)\le S`$ is unchanged. This is the input used for the height transfers after [pinned Mass §2](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/center35_20261212/mass.md#2-carrier-heights), not a new local inert-prime theorem.

## Second consequence: the full upstairs incidence height

Let $`g:Y\to A`$ be a fixed dominant map from a smooth proper resolution. Let $`J`$ be a reduced sum of upstairs prime divisors with images in pairwise intersections of distinct geometric components of $`D`$, using an actual rational sum or normalized absolute heights over a fixed splitting field. Every component of $`J`$ has coefficient at least two in $`g^*D`$, because both local Cartier components pull back with positive integral multiplicities there. Therefore $`g^*D-J`$ is effective and has the **same support** as $`g^*D`$. Spread this support equality and the morphism out at good primes, enlarging the fixed set if needed. If a good prime is counted by $`N_D^{(1)}(g(y))`$, the residual order is at least one, independent of the contact depth. At bad and archimedean places use a lower bound for the effective residual height. Additivity and functoriality give the full global inequality
```math
h_J(y)\le h_D(g(y))-N_D^{(1)}(g(y))+O(1)\le \epsilon S+O_\epsilon(1).
```
This takes care of the zero–pole blowup's carrier incidence height, the common upstairs components over $`Z\cap P`$, and pairwise cross-direction carrier incidences among the included markers. The argument bounds **heights**, not only the number of affected primes. Fixed multiplicities of such components require only rescaling the chosen tolerance.

In the notation of [pinned Mass §6](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/center35_20261212/mass.md#6-the-two-residual-divisors), the reduced divisor $`B_1^Z+B_2^Z+T_Z`$ accounts for each good $`Z`$ hit at least once. Combining that fact with $`h_Z-N_Z^{(1)}\le\epsilon S+O_\epsilon(1)`$ yields (7):
```math
h_{g^*Z_1-B_1^Z}+h_{g^*Z_2-B_2^Z}\le h_{T_Z}+\epsilon S+O_\epsilon(1).
```
All support and comparison constants here belong to the particular fixed resolution, and can be enlarged on the finitely many such models when those models are supplied.

## What remains separate

The carrier cut, its constants and geometric presentations still need actual effective certification. A proper cut is not itself a computed finite list of orbit labels. Product and fixed-label surface calls, the finite normalization cases in Mass §5, the remaining moving threefold calls, the comparison blowup in §7, and relative and codimension-two estimates in §8 are not consequences of this note. In particular the full incidence statement applies only to pullbacks of two distinct components of this fixed carrier boundary, not to arbitrary intersections in the moving variables.

## Finite reproducibility

Run the standard-library checker from this directory:

    /usr/bin/python3 -B check_all.py

It computes the labeled points and field identities exactly in $`\mathbf Q(\sqrt2)`$ on both parities, both torsion translates, and positive and negative nonzero labels, including the case $`H=O`$. It separately replays bounded integer contact and residual-order cases as checks of the local counting conventions. It does not evaluate a Vojta estimate, verify its effective hypotheses, or replace the function-field and divisor proofs.
