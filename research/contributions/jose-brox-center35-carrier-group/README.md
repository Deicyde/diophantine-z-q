# The rank-one group of the alternate Center 35 carrier

This note proves the Mordell–Weil group used as a premise in [the coefficient bounds](https://github.com/elliotglazer/diophantine-z-q/pull/192). It follows the [alternate deck, §§1–2](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/alternate_carrier_20261213/gamma_minus_deck_20261212.md#L7-L57), and separates the exact 2-isogeny descent and saturation from the proof that suitable auxiliary primes exist.

## Statement

Let \(\rho^2=2\), \(K=\mathbb Q(\rho)\), \(d=7-4\rho\), \(\Gamma=3d^2\), \(b=12-7\rho\). Put \(R=(-1,-b)\) on \(E:y^2=x^3-\Gamma x\), and let \(T=(0,0)\). For its degree-two quotient \(E_1:y^2=x^3+4\Gamma x\), let \(T_1=(0,0)\), \(R_1=\phi R\), and let \(\psi\) be the dual isogeny. We prove
\[
  E(K)=\mathbb ZR\oplus\{O,T\},\qquad E_1(K)=\mathbb ZR_1\oplus\{O,T_1\},\qquad
  \psi E_1(K)=2E(K),\quad \phi E(K)=\mathbb ZR_1.
\]
We use the usual Mordell–Weil and canonical height theorems over number fields ([Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., VIII.6.7 and VIII.9.3](https://doi.org/10.1007/978-0-387-09494-6_VIII)). The height below is the absolute logarithmic Weil height; \(2\widehat h\) is the canonical normalization for the abscissa map.

## The two squareclass images

For the curves \(E_c:y^2=x^3+cx\) and \(E_{-4c}\), the abscissa squareclass map assigns \(x\) on affine nonzero abscissae, \(c\) at \((0,0)\) and \(1\) at the identity. It is a homomorphism by the chord product: for a nonvertical chord or tangent not through \((0,0)\) the product of the three abscissae is the square of the intercept; a line through \((0,0)\) has product \(c\) for the other two abscissae. Vertical chords give inverse points with identical abscissa, and translation by \((0,0)\) replaces \(x\) by \(c/x\). These identities cover the exceptional points as well.

The kernel on \(E_{-4c}\) is the image of the isogeny \(\phi(x,y)=(x+c/x,y(1-c/x^2))\). The image has square abscissa since \(x+c/x=(y/x)^2\); when it maps another two-torsion point to the marked point, its target class \([-4c]\) is trivial. Conversely if \((u,v)\) has \(u=t^2\ne0\), take \(x=(u+v/t)/2\) and \(y=tx\). Then \(x^2-ux+c=0\) gives \(x\ne0\) and \(\phi(x,y)=(u,v)\). If the marked target has trivial class, \(-c\) is square and a point with \(x^2=-c\) maps to it. The identity lifts to the identity. Applying the same argument to the reverse degree-two map, whose target is identified with \(E_c\) by dividing coordinates by \(4,8\), gives the kernel \(\psi E_{-4c}(K)\) on \(E_c(K)\). The composite is doubling.

For \(K\), the integer ring is \(\mathbb Z[\rho]\), of discriminant \(8\). The real quadratic Minkowski bound is \(\sqrt 8/2<2\), so the class number is one. The unit \(1+\rho>1\) generates the positive-at-the-first-place units: multiply any positive unit by a power of \(1+\rho\) to put its first value in \([1,1+\rho)\). A strictly interior value \(u\) would satisfy \(u'=\pm1/u\) at the other embedding, with \(0<(u-u')/(2\sqrt2)<1\), contradicting the integral coefficient of \(\rho\). Hence the unit squareclasses are \(1,-1,1+\rho,-1-\rho\), distinguished by their real signs.

At a finite prime not dividing \(c\), the equation \(y^2=x(x^2+c)\) forces \(v(x)\) even: for \(v(x)<0\) the cubic term dominates, and for \(v(x)>0\) the linear term dominates. Here the only candidate primes for odd valuation are over 2, 3 and 17. At the prime \((d)\) of norm 17, both linear coefficients have valuation 2; an odd \(v(x)\) is impossible except possibly \(v(x)=1\) by the same dominance argument. Then \(x=du\) would require \(u^2=3\) or \(u^2=-12\) in the residue field for \(E\) or \(E_1\), respectively. Neither is a square modulo 17. At \((\rho)\) the respective linear coefficients have valuation 0 and 4, so any odd \(v(x)\) makes \(3v(x)\) and \(v(x)+v(c)\) unequal odd integers, which is impossible. The prime 3 is inert since 2 is not a square modulo 3.

On \(E_1\) every nonzero abscissa is totally positive. Consequently its squareclasses are \(1,3\): class number one leaves a unit times a power of 3 after removing all even prime valuations, and total positivity makes the unit square. Both occur at \(O,T_1\). On \(E\), \(R,T\) give the classes \(-1,-3\), and thus also 3. Multiplying a class by 3 if necessary makes its valuation at 3 even. For an affine representative with even \(v_3(x)\), the order cannot be positive, since \(v_3(c)=1\) would then make the linear term have odd order. At nonpositive order the cubic term has strictly smaller valuation, so the unit part of \(x\) must reduce to a square. Thus the remaining unit squareclass is \(1\) or \(-1\): \(-1=\bar\rho^2\) in \(\mathbb F_9\), whereas \(1+\bar\rho\) has norm \(-1\) to \(\mathbb F_3\) and is not square. The points \(O,T\) already give the specified classes. The two images therefore have sizes 4 and 2. In particular \(\ker\psi=\{O,T_1\}\) does not lie in \(\phi E(K)\), and
\[
  [E(K):2E(K)]
   =[E(K):\psi E_1(K)]\,[E_1(K):\phi E(K)+\ker\psi]
   =4\cdot 2/2=4 .
\]

## Torsion and the odd index

The accepted [finite arithmetic package](https://github.com/elliotglazer/diophantine-z-q/pull/190) gives group orders 8 and 34 at the places \((7,\rho-3)\) and \((41,\rho-17)\), and order 8 for \(R\) at the first. Prime-to-residue-characteristic rational torsion injects into a good reduction: the kernel of reduction belongs to the formal group, on which a prime-to-residue-characteristic multiplier has invertible linear coefficient. The two group orders therefore exclude 7- and 41-primary rational torsion and bound every other primary part by their common divisor 2. Hence \(E(K)_{\rm tors}=\{O,T\}\). By finite generation, index 4 for \(2E(K)\) gives rank one. The order-eight specialization proves both that \(R\) is not torsion and that its index on the free quotient is odd: an even multiple in a group of order eight, plus a two-torsion element, has order at most four. Adjusting the sign and torsion translate of a free generator \(P\), write \(R=[n]P\) with \(n>0\) odd.

## Height saturation

Work over \(L=K(\sqrt3)\) and put \(z=x/(\sqrt3 d)\). The abscissa of \(P\) has squareclass \(-1\), since the abscissa map is a homomorphism and \(n\) is odd. Its valuation at \((d)\) is even. Each extension to \(L\) of this prime is unramified (the polynomial for \(\sqrt3\) is étale there), so \(z(P)\) has the same odd valuation at every such place, with magnitude at least one when 17 has valuation one. The contribution at these places to \(h(z(P))\), or to \(h(z(P)^{-1})=h(z(P))\), is at least \(\frac12\log17\). The factor \(1/2\) is the total normalized local weight over the one norm-17 prime of the quadratic field \(K\). At \(R\), \(z(R)=-1/(\sqrt3 d)\), whose inverse is integral and has modulus greater than one at every real embedding. Its absolute norm in \(L\) has magnitude \(51^2\), so \(h(z(R))=\frac12\log51\).

The chord-and-tangent duplication formula is
\[
 z(2Q)=\frac{(z(Q)^2+1)^2}{4z(Q)(z(Q)^2-1)}
\]
for a nontorsion point \(Q\). Homogenize to forms \((X^2+Y^2)^2\) and \(4XY(X^2-Y^2)\). At a real place their maximum absolute value lies between \(\max(|X|,|Y|)^4\) and \(4\max(|X|,|Y|)^4\). At an odd finite place normalize the max norm to one; the two reductions cannot vanish together, so no error occurs. At a place above 2 with \(v(2)=1\), a nonunit coordinate after normalization makes the first form a unit. If both are units, write \(z=X/Y\). If \(v(z^2+1)\le1\), the first form has valuation at most 2. Otherwise \(v(z^2-1)=1\), so the second has valuation 3. Thus
\[
 -3\log 2\ \le\ h(z(2Q))-4h(z(Q))\ \le\ 2\log 2.
\]
The total archimedean weight is one and the sum of the normalized local weights over 2 is one. Iterating and taking the canonical limit (multiplication by the fixed coordinate factor changes height by a bounded amount) yields
\[
 h(z(Q))-\log 2\ \le\ 2\widehat h(Q)\ \le\ h(z(Q))+\tfrac23\log 2.
\]
Finally \(51^3 2^{58}<17^{27}\) gives \(\frac12\log51+\frac23\log2<9(\frac12\log17-\log2)\). Hence \(2\widehat h(R)<18\widehat h(P)\), and the quadratic height law for \(R=[n]P\) implies \(n^2<9\). The only positive odd possibility is \(n=1\).

Now \(\phi E(K)=\mathbb ZR_1\) since \(\phi T=O\), and its index in \(E_1(K)\) is two by the squareclass calculation, with other coset represented by \(T_1\). Both \(\psi E_1(K)\) and \(2E(K)\) have index four in \(E(K)\), and the latter lies in the former, so they are equal.

## Scope and replay

Run `python3 -B check_all.py` for the finite arithmetic constants and reduction counts used above. The proof of the rank and saturation uses the squareclass and height arguments, not a finite search for generators. The global distribution of auxiliary primes, the signed root comparisons, the existence of defining parameters, and the complete Diophantine argument remain outside this note.
