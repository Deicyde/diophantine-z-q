# Center 35. A single signed label for all isolated contacts

## 1. Result and notation

This note derives necessary conditions on a rational solution of Jose Brox's alternate quartic (with ChatGPT). See [Transfer §§1–4](https://github.com/elliotglazer/diophantine-z-q/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/alternate_carrier_20261213/transfer.md), [the alternate carrier §§5–6](https://github.com/elliotglazer/diophantine-z-q/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/alternate_carrier_20261213/gamma_minus_deck_20261212.md) and [the signed roots](https://github.com/elliotglazer/diophantine-z-q/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/center35_20261212/odd_roots.md) in the source bundle of [#183](https://github.com/elliotglazer/diophantine-z-q/pull/183). We use the equations in [the integer-lift note, §2](../center35-integer-lifts/README.md). The rows here are the original ones. The triangular substitution in [the compression note](../jose-brox-conditional-compact35/README.md) gives the same input projection.

Write $`K=\mathbb{Q}(\rho),\ \rho^2=2,\ d=7-4\rho,\ \Gamma=3d^2,\ b=12-7\rho,\ \theta=-1`$. Use the curves, points and isogenies

```math
\begin{aligned}
 E&:y^2=x^3-\Gamma x,& R&=(-1,-b),& T&=(0,0),\\
 E_1&:y^2=x^3+4\Gamma x,& R_1&=\phi R,& T_1&=(0,0),\\
 \phi(x,y)&=(x-\Gamma/x,y(1+\Gamma/x^2)),&&\psi\phi=[2].&&
\end{aligned}
```

Use $`S=y/x`$ on either curve, $`\psi`$ the dual isogeny, and $`\mathcal A=\operatorname{Res}_{K/\mathbb{Q}}E_1`$. On this surface take exactly the four functions $`t`$ and the divisors $`Z,P`$ in [the carrier height note, Fixed inputs](../jose-brox-center35-carrier-height/README.md). Here $`Z`$ denotes the reduced zeros of $`t`$, and $`P`$ its reduced poles. Use $`x,F`$ for the affine plane coordinates, with $`x(C)`$ reserved for the abscissa of a curve point. A slot at a good prime means one of the two embeddings of $`K`$ into an unramified extension of $`\mathbb{Q}_p`$, with valuation normalized at $`p`$.

**Coefficients.** Take the primes and parameters as in [the fixed-curve note, Actual coefficient interface](../jose-brox-center35-fixed-curve-signs/README.md), with a finite set $`\mathcal Q`$ of good split primes as in [the split-prime lemma](../jose-brox-center35-split-primes/README.md) and $`\Lambda`$ an eligible inert prime as in [the inert-prime lemma](../jose-brox-center35-inert-primes/README.md). Thus the cyclic reductions of $`R`$ contain $`T`$ as unique element of order two. Use

```math
 \alpha=(1,3,7),\quad\ell=\Lambda,\quad Q_*=\prod_{q\in\mathcal Q}q,\quad
 \chi=Q_*/\Lambda,\quad \kappa_B=7\chi/3,\quad\mu=1/(\Lambda Q_*),\quad
 \gamma=\frac{7^{10}}{1+120\cdot7^{10}} .
```

Omit every prime at most 7, the prime 17 and the support of $`\gamma,\gamma\pm1`$ from the choices. Set $`c_i=\alpha_i+1+1/(4\alpha_i)`$, $`B_0=\kappa_B\Lambda c_1c_2/c_3,\ C_0=-(B_0+\gamma^2\Lambda^2/B_0)/Q_*`$.

**Signed comparison.** Identify $`\mathcal A(\mathbb{Q})=E_1(K)`$. For every rational solution with $`W=X\ne0`$ there is a single nonzero integer $`n`$ and a torsion choice $`\tau\in\{O,T\}`$. Write $`e\in\{0,1\}`$ for its parity, $`a_n=[(n-e)/2]R_1`$ and $`t=t_{e,\tau}(a_n)`$. Set $`x=A/\Lambda`$, $`F=W^2/(\Lambda t)`$. Then $`xFt\ne0`$ and the following conditions hold.

**Auxiliary primes.** All six primary forms

```math
 D_{i,\pm}=G_0+2\alpha_i X_0\pm F_h
 \quad\text{on}\quad [X_0:F_h:G_0]=[x:F:1]
```

are nonzero. Evaluate their orders in a primitive integral frame. The sum is odd at each of $`\Lambda`$ and $`q\in\mathcal Q`$. At $`\Lambda`$, $`v_\Lambda(t)=0`$ or is even and at most $`-4`$. At each $`q`$, $`v_q(t)`$ is even.

**Ordinary primes.** Outside a fixed finite support and $`\Lambda`$, suppose exactly one form has order one, all the others order zero, the three primitive plane entries and $`W`$ are units, and $`a_n`$ avoids $`Z,P`$ on reduction. Then

```math
 W\equiv n\pmod p .
```

The support in the second condition may depend on $`\mathcal Q`$ and the fixed geometry, but is independent of $`\Lambda`$ and of the solution. We prove only this unit case of the ordinary comparison. This is the implication needed when simple contacts are counted after charging intersections and nonunits. The height estimates and the global choice of parameters are separate.

## 2. Recovering the center and reference

Write $`\lambda,D`$ for the field coordinates, $`s_r,t_r,L`$ for the last three field variables, $`Z_r`$ for the row variable in the reference equations and $`a=W^2`$. The subscripts distinguish these from the signed source and its zeros. The six field equations are

```math
\begin{aligned}
 D(D-a)&=\Gamma\lambda^4,\qquad E_c=\lambda^2,\\
 fg&=-\lambda^2+4(1+\Gamma)\lambda Z_r,& (f+g)^2&=16b^2 Z_r(\lambda-4Z_r),\\
 -s_r^2&=L(L+a),& -t_r^2&=L(L+2D)+aD .
\end{aligned}
```

In the first equation we have substituted $`E_c`$. Write $`u=s_r+t_r,\ v=s_r-t_r`$. In the comparisons use

```math
 J=\operatorname{Tr}(f-u),\ M=-\operatorname{Tr}(\rho(u+f)),\quad
 K_c=\operatorname{Tr}(g-v),\ N=-\operatorname{Tr}(g+\lambda).
```

If $`\lambda=0`$ then $`D=0`$ or $`a`$. The two reference equations force $`f=g=Z_r=0`$, since $`-1`$ is nonsquare in $`K`$. The last row gives $`-t_r^2=L^2`$ or $`(L+a)^2`$, hence $`t_r=s_r=0`$. Both comparisons now give $`\Phi=0`$ and $`\mu W=0`$, impossible. Thus

```math
 C=(D/\lambda^2,DW/\lambda^3)\in E(K),\qquad S(C)=W/\lambda .
```

By [the group theorem](../jose-brox-center35-carrier-group/README.md), $`E(K)=\mathbb{Z} R\oplus\{O,T\}`$, $`E_1(K)=\mathbb{Z} R_1\oplus\{O,T_1\}`$. Write $`C=[m]R+\tau`$, with $`m\ne0`$ since $`y(C)\ne0`$.

For $`H`$ on $`E_1`$ put $`\xi=S(H),\ q=x(H)-4\Gamma/x(H)`$, so $`q^2=\xi^4-16\Gamma`$, $`\psi H=(\xi^2/4,\xi q/8)`$. Define

```math
 Z_0=(\xi^2+4)^{-1},\quad F_0=(q-2b\xi)Z_0,\quad F_-=-(q+2b\xi)Z_0.
```

At $`O,T_1`$ the triples $`(F_0,F_-,Z_0)`$ are $`(1,-1,0),(-1,1,0)`$ by continuation. Translation by $`T_1`$ negates $`\xi,q`$ and both roots. The addition law gives

```math
 x(\psi H+R)=\theta F_0(H)^2,\quad x(\psi H-R)=\theta F_-(H)^2,\quad F_-(H)=F_0(H-R_1).
```

Indeed use the slopes $`(\xi q/8\pm b)/(\xi^2/4+1)`$, subtract $`\xi^2/4-1`$ from their squares and use $`b^2=\Gamma-1`$. The last equality holds up to sign by $`\psi R_1=2R`$, and $`F_-(R_1)=1=F_0(O)`$ fixes the sign.

Every reference triple $`(f,g,Z_r)/\lambda`$ has this form. At $`Z_r=0`$ the two displayed constant triples exhaust the possibilities. Otherwise write its entries $`f_0,g_0,z_0`$, recover $`\xi=-(f_0+g_0)/(4bz_0)`$, $`q=(f_0-g_0)/(2z_0)`$. The rows give $`1/z_0=\xi^2+4`$ and $`q^2=\xi^4-16\Gamma`$. Thus $`x=(\xi^2+q)/2`$ is nonzero with $`x^2-\xi^2x+4\Gamma=0`$ and $`H=(x,\xi x)`$ works. Write $`H=[h]R_1+\tau_H`$ with $`\tau_H\in\{O,T_1\}`$.

## 3. The moving chord fixes the relative sign

Put

```math
 \kappa=W\lambda,\quad w=D-a/2,\quad l=2L+D+a/2,\quad z=w^2-a^2/2 .
```

By the [moving-pair calculation and squareclass argument](../jose-brox-center35-coefficient-bounds/README.md), $`wuv\ne0`$, $`\theta(u^2+v^2)+w^2=l^2,\ z=\theta uv+lw,\ z^2=w^4-\Gamma\kappa^4`$, and

```math
 X'^3-\Gamma\kappa^4 X'-(lX'+\theta uvw)^2
 =(X'-\theta u^2)(X'-\theta v^2)(X'-w^2).
```

Here only the identities over $`K`$ and the group in §2 are needed. The line $`\kappa^3 y=l\kappa^2 x+\theta uvw`$ has intersections $`P_u,-P_v,-P_a`$ in that order of scaled abscissae $`X'=\kappa^2x`$, with multiplicity. The first two have abscissa class $`\theta`$. Since $`R,T`$ have independent classes $`[-1],[-3]`$, write $`P_u=[2i+1]R,\ P_v=[2j+1]R`$, so $`P_a=P_u-P_v=[2(i-j)]R\ne O`$. Using §2, choose

```math
 U=[i]R_1+\tau_U,\quad V=[j]R_1+\tau_V,\qquad
 u=\kappa F_0(U),\quad v=\kappa F_0(V).
```

Each sign is attainable since $`T_1`$ negates $`F_0`$.

For independent points $`U,V`$ on $`E_1`$ let $`c`$ be the intercept of the line through $`\psi U+R,-(\psi V+R)`$. One has

```math
 \frac{c}{\theta F_0(U)F_0(V)}=\frac{S(U-V)}2 .
```

Indeed the product of the three abscissae is $`c^2`$. The square of the left side is therefore $`x(\psi(U-V))`$, the square of the right. The sign is constant in the function field. At $`(R_1,O)`$, direct substitution gives $`F_0(R_1)=(138721-51240\rho)/71571`$ and both displayed sides equal $`(-144+77\rho)/23`$. This is also the signed intercept in §4 of [the integer-lift note](../center35-integer-lifts/README.md). At coincidence the slope extends as $`(x_1^2+x_1x_2+x_2^2-\Gamma)/(y_1+y_2)`$, since the common ordinate of the two odd multiples is nonzero. A vertical line would give $`P_a=O`$.

Return to the actual line. Its intercept is $`\theta uvw/\kappa^3`$, hence $`D_1=U-V`$ has $`S(D_1)=2w/\kappa`$. From the line at the third intersection, $`y(P_a)=-wz/\kappa^3`$. Now $`\psi D_1=P_a`$, so $`q(D_1)=-4z/\kappa^2`$ in the notation of §2 and

```math
 x(D_1)=2(w^2-z)/\kappa^2=a^2/\kappa^2 .
```

These identify $`D_1=\phi C`$, since $`x(\phi C)=S(C)^2=a^2/\kappa^2`$ and $`S(\phi C)=(x(C)+\Gamma/x(C))/S(C)=2w/\kappa`$. Both coordinates matter here. Thus

```math
 i-j=m,\qquad \tau_U=\tau_V .
```

Let $`\epsilon(O)=1,\epsilon(T_1)=-1`$. Fix

```math
 \sigma=\epsilon(\tau_U)\epsilon(\tau_H),\qquad n=\sigma m .
```

This choice is made before any ordinary prime is examined.

## 4. The affine chart and the auxiliary places

Negating the free index leaves $`x(C)`$ unchanged, since $`\tau=-\tau`$. Consequently the source of §1 satisfies

```math
 t^2=\operatorname{Nm}_{K/\mathbb{Q}}(1-\Gamma/x(C)^2),\qquad
 D=W^2/(1-\Gamma/x(C)^2),\qquad \operatorname{Nm}D=\Lambda^2 F^2 .
```

Indeed the first identity is the rational-function identity of [the carrier height note](../jose-brox-center35-carrier-height/README.md) evaluated at $`a_n`$, and the second follows from the center equation. The label avoids the marked fibers in characteristic zero. We may use this particular $`t`$ because [the fixed-curve argument](../jose-brox-center35-fixed-curve-signs/README.md) covers either choice of square root $`\Lambda F`$.

At each auxiliary place the reduction of $`C`$ lies in the group generated by the reduction of $`R`$, because that group contains $`T`$. The two other nonzero two-torsion points cannot occur. Thus $`1-\Gamma/x(C)^2`$ is a unit, including at reduction $`O`$, except at $`T`$ where it has pole order four times the contact depth. At an inert prime the norm weight is two. At a split prime the two orders add. This proves the conditions on $`v(t)`$.

In particular $`v_\Lambda F=2v_\Lambda W-1-v_\Lambda t`$ is odd. Hence $`F\ne\pm1`$. The contact and reciprocal rows give

```math
 AP=(\Lambda^2-\operatorname{Nm}D)/4\ne0,\qquad BT_g=\gamma^2 A^2\ne0.
```

Here $`P`$ in $`AP`$ is the row variable. No two forms can vanish at the point. At one shift this would require $`F=0`$. At distinct shifts it either forces $`x=0`$ or makes $`F`$ a signed ratio of a difference and a sum of distinct shifts, a unit at $`\Lambda`$. A single vanishing form would give exactly one zero in the three $`N_i=\alpha_iA+P/\alpha_i+\Lambda`$, contradicting $`BN_3=\kappa_B N_1 N_2`$.

Let $`\Delta`$ be the product of the six affine forms. Multiplying $`4\alpha_i A N_i=\Lambda^2((1+2\alpha_i x)^2-F^2)`$ for all three $`i`$ gives

```math
 \frac{\chi\Delta}{AB}=\left(\frac{8\alpha_1\alpha_2 A N_3}{\Lambda^3}\right)^2 .
```

At the chosen auxiliary places the field, point, unit and reduction hypotheses of [the four trace bounds](../jose-brox-center35-coefficient-bounds/README.md) hold. They give $`v_p(J),v_p(K_c),v_p(M),v_p(N)\ge\min(v_p W,2v_p W)`$. At a split packet prime $`v_p(B_0)=1,\ v_p(C_0)=-2`$, since $`c_i`$ are units. At $`\Lambda`$, $`B_0,C_0`$ are units. At both kinds of primes $`v_p(\gamma)=0,\ v_p(\mu)=-1`$. With $`K=K_c,\ R=R_g,\ V=V_g,\ T=T_g,\ Y=Y_g`$ in the notation of [the all-depth parity lemma](../jose-brox-center35-local-parity/local-parity.md), its equations are the literal rows with $`\eta=2`$, including the term $`\mu W`$. It gives even $`v_p(AB)`$. As $`v_p(\chi)=\pm1`$, $`v_p(\Delta)`$ is odd. A change of plane frame changes the sum of orders by a multiple of six.

## 5. Two poles in each comparison

For the ordinary primes omit the primes excluded in §1, the packet primes, bad places of the fixed curves, morphisms and divisors above, and the finite support where $`[2]R`$ reduces to $`O`$ in either slot. Take $`p\ne\Lambda`$ satisfying the ordinary hypotheses. Thus $`\Lambda,Q_*,\mu,\kappa_B`$ are units, $`C_0`$ is integral and $`\gamma,\gamma\pm1`$ are units. The exclusions are uniform in $`\Lambda`$. In particular one does not have to exclude prime factors of the numerator of $`C_0`$.

The plane entries are units, so orders of individual forms agree with those in the affine chart. By the contact identities $`A`$ is a unit and $`b_p=v_p(B)=\pm1`$, since exactly one $`N_i`$ has order one. Then $`v_p(T_g)=-b_p`$. Write

```math
 \Phi=\mu A(B+T_g)+\mu^3W^4+C_0,\quad MR_g=J^2+\Phi,\qquad
 NV_g=K_c^2+2\Phi+\mu W .
```

The marker $`\mu A(B+T_g)`$ has order $`-1`$, the other shifts are integral and 2 is a unit. Both right sides are nonzero by parity. In particular neither denominator vanishes here.

**Integral outputs.** Put $`r=v_p(R_g), d_v=v_p(V_g)`$. Elimination from the matrix yields

```math
 G=\frac{AR_g^2-BV_g^2}{A^2(1-\gamma^2)},\qquad
 Y_g=\frac{AV_g^2-T_gR_g^2}{A^2(1-\gamma^2)} .
```

The determinant is a unit and in each numerator the orders have opposite parity. Hence $`v_p(GY_g)=\min(4r-b_p,4d_v+b_p)`$. If $`j_0=\min(r,d_v)<0`$, this odd minimum is at most $`4j_0+1<2j_0\le r+d_v`$. It is also negative. Hence $`\mathcal H=(1-\gamma)^2A^2-2R_gV_g+GY_g`$ has odd order. But $`v_p(AB)`$ is odd. The terminal-parity argument of [the parity lemma](../jose-brox-center35-local-parity/local-parity.md) gives even or infinite order for $`\mathcal H`$ from the five terminal rows alone, a contradiction. Thus $`r,d_v\ge0`$.

**Forced pairing.** In either comparison let $`j_p`$ be the order of the numerator projection $`J`$ or $`K_c`$ before squaring, and $`m'`$ the order of the denominator $`M`$ or $`N`$. Then

```math
 m'\le\min(2j_p,-1)<j_p,\qquad m'<0 ,
```

allowing $`j_p=+\infty`$. In each slot $`D=W^2/(1-\Gamma/x(C)^2)`$ and $`\lambda=W/S(C)`$ are integral. Indeed the zero and pole markers are avoided. Even if the reduction is $`O`$, $`1/S`$ is regular there.

In a given slot $`f,g`$ cannot both be polar, since a pole forces the corresponding point $`\psi H\pm R`$ to reduce to $`O`$, and these points differ by the nonformal $`[2]R`$. Nor can $`u,v`$ both be polar there. For integral $`L`$ both moving squares are integral. For $`L`$ of pole depth $`b'>0`$, both $`s_r,t_r`$ have depth $`b'`$, so the larger pole depth of $`u,v`$ is $`b'`$. The difference of the squares gives $`v_p(uv)\ge-b'`$, since the leading $`L^2`$ cancels. This precludes a second pole.

There are therefore at most four poles among the eight slot entries of $`f,g,u,v`$. The first row needs at least two among $`u,f`$, since a unique pole would give $`j_p=m'`$ with a unit multiplier. In the second row $`N`$ needs a pole of $`g`$. Without any pole of $`v`$, $`K_c\equiv-N`$ modulo integrals, also impossible. Thus there are exactly two poles per comparison, $`g,v`$ each with a single pole. Since $`f,g`$ together and $`u,v`$ together each contribute at most two, $`f,u`$ also have a single pole each.

If $`f,u`$ were polar in opposite slots, $`M`$ would equal $`\pm\rho J`$ modulo integrals because the two images of $`\rho`$ are opposite. This contradicts $`j_p>m'`$. Thus $`u,f`$ pair in one slot and $`v,g`$ in the other. In both pairs the leading pole terms agree. Indeed each denominator has order at least the lesser of the two corresponding entry orders. Since $`j_p>m'`$, the difference in that projection has strictly larger order than this minimum. The other slot is integral. Dividing both entries of a pair by the same integral nonzero $`\lambda`$ preserves both polarity and agreement to leading order.

## 6. The sign is independent of the prime

Consider first the slot where $`u,f`$ pair. The points $`[2i+1]R,[2h+1]R`$ are formal. The actual reduction order $`c`$ of $`R`$ there divides both odd labels and is odd. The reduced order of $`R_1`$ is also $`c`$, since the kernel of $`\phi`$ has order two. Thus $`U,H`$, after removing their $`T_1`$ shifts, both reduce to $`[(c-1)/2]R_1`$. At either preimage of $`-R`$, the rational function

```math
 \frac{F_0(H)}{S(\psi H+R)}
```

is a unit. Indeed its square is $`1/(\theta(1-\Gamma/x(\psi H+R)^2))`$, a unit on the good integral model at those points. Regularity of the quotient and its inverse follows by integral closedness. Translation by $`T_1`$ negates the quotient. Thus in this slot the two leading units differ by exactly the sign $`\sigma`$ of §3.

For either odd label $`b'`$ in this slot write $`\mathcal L_{b'}`$ for the formal logarithm of $`[b']R`$, in the parameter $`-1/S`$. On positive-depth arguments the logarithm has the same leading term as the parameter, by integrality of the invariant differential and $`p>2`$. It is nonzero here by nontorsion. The matching leading terms of $`W F_0(U)`$ and $`F_0(H)`$ give equal logarithm orders and

```math
 W\equiv\sigma\frac{\mathcal L_{2i+1}}{\mathcal L_{2h+1}}\pmod p .
```

The ratio is a unit. Multiplication of formal points gives $`(2h+1)\mathcal L_{2i+1}=(2i+1)\mathcal L_{2h+1}`$ exactly. Thus we can multiply through to get $`W(2h+1)\equiv\sigma(2i+1)`$ even if neither label is a unit.

In the other slot compare $`V,H-R_1`$, using $`F_-(H)=F_0(H-R_1)`$. The same reasoning gives $`W(2h-1)\equiv\sigma(2j+1)`$, because $`\tau_V=\tau_U`$. Subtract and divide by 2 to obtain $`W\equiv\sigma(i-j)=n\pmod p`$. This proves the claimed simultaneous comparison. The integer depends only on the original solution and the chosen lifts in characteristic zero.
