# The split-prime packet-size bound for Center 35

This note isolates the analytic step used after [the split-prime existence result](https://github.com/elliotglazer/diophantine-z-q/pull/194). It follows the [pinned Gaussian sieve argument](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/center35_20261212/smooth-orders.md). The conclusion concerns the size of the joint period; it does not include subsequent lifting or height arguments.

Let \(\mathcal Q\) be any fixed positive-density Chebotarev set of rational primes congruent to \(1\bmod4\). For all sufficiently large \(Y\), there is a subset of the primes in \(\mathcal Q\cap[Y/2,Y]\) of size \(L\gg_{\mathcal Q}Y/\log Y\) such that at every selected prime \(q\), every group order of a curve \(y^2=x^3-\gamma x\) with \(\gamma\in\mathbb F_q^\times\) has all its prime factors at most \(Z=Y/(\log Y)^4\). In particular, if \(M\) is the least common multiple of the two marked reduction point orders at each selected prime for the carrier of #194, then \(2^L>4M\). No independence of the two reduction slots is required.

## Gaussian norms

For \(q\equiv1\bmod4\), the automorphism \((x,y)\mapsto(-x,iy)\) is defined over \(\mathbb F_q\). The arithmetic Frobenius commutes with it; hence it is in \(\mathbb Q(i)\) inside the geometric endomorphism algebra. Indeed the latter is a quadratic field or quaternion algebra once it contains \(i\), and the centralizer of the quadratic subfield in either case is that subfield. Frobenius is integral and has norm \(q\), so is, up to a unit or conjugation, a Gaussian prime \(\pi\) of norm \(q\). The group order is the norm of one minus Frobenius, hence one of \(\operatorname N(\pi-\zeta)\) for \(\zeta\in\{1,-1,i,-i\}\). These standard facts use the classification of the geometric endomorphism algebra and the Frobenius characteristic polynomial (see [Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., III.9 and V.2.3](https://doi.org/10.1007/978-0-387-09494-6)). By Hasse each order is at most \(2Y\) for large \(Y\).

Suppose a rational prime \(p>Z\) divides an order. Then \(p^2>2Y\) for large \(Y\). It is not ramified, and cannot be inert since its appearance in a Gaussian norm would then force divisibility by \(p^2\). Thus a Gaussian prime \(\beta\) of norm \(p\) divides \(\pi-\zeta\). Write \(\pi=\zeta+\alpha\beta\), so \(1\le d=\operatorname N\alpha\le 2(\log Y)^4\). For each fixed \(\alpha\) and \(\zeta\), it suffices to count \(b\in\mathbb Z[i]\) in the disk of radius \(R_d=(2Y/d)^{1/2}\) with \(\operatorname Nb\) and \(\operatorname N(\zeta+\alpha b)\) both rational primes greater than \(Z\).

## Uniform upper bound for a fixed cofactor

Put \(D=Y^{1/100}\). Use the primes \(\ell\equiv1\bmod4\) with \(5\le\ell\le D\), \(\ell\nmid d\). Under \(\mathbb Z[i]/\ell\simeq\mathbb F_\ell^2\), each coordinate of \(b\) must avoid two distinct values, zero and the corresponding entry of \(-\zeta/\alpha\). Thus the fraction of excluded classes is \(g(\ell)=1-(1-2/\ell)^2\). Extend \(g\) multiplicatively on squarefree products of the chosen primes. The count in the simultaneous excluded classes for modulus \(m\) is
\[
  \pi R_d^2g(m)+O(R_dm+m^2).
\]
Indeed each individual residue class has disk count \(\pi R_d^2/m^2+O(R_d/m+1)\), by tiling with squares of side \(m\). There are at most \(m^2\) classes.

For completeness, use real weights \(\lambda_a\) supported on squarefree products \(a\le D\) of the sieving primes, with \(\lambda_1=1\). Square the sum of weights over products of the excluded primes at each point \(b\); the square equals one on survivors. The area coefficient after expansion is
\[
 \sum_{a,b}\lambda_a\lambda_b g([a,b])
 =\sum_{m\le D}\frac{1}{h(m)}
       \left(\sum_{a:\,m\mid a}\lambda_a g(a)\right)^2,\qquad
 h(\ell)=g(\ell)/(1-g(\ell)).
\]
Here \(h\) is multiplicative and the identity follows from \(1/g((a,b))=\sum_{m\mid(a,b)}1/h(m)\). All sums are restricted to the squarefree products in the support, with \(g(1)=h(1)=1\). For \(J=\sum_{m\le D}h(m)\), prescribe the inner sum to be \(\mu(m)h(m)/J\). Inversion over multiples gives \(\lambda_1=1\) and area coefficient \(1/J\). It also gives \(|\lambda_a|\le h(a)/g(a)\le a\): factor \(h\) on multiples of \(a\), bound the remaining sum by \(J\), and use \((1-2/\ell)^{-2}\le\ell\) for \(\ell\ge5\). The total disk error is \(O(R_d D^6+D^8)\), using at most \(D^2\) pairs, weights bounded by \(D^2\) in product, and moduli at most \(D^2\). Since \(D<Z\) for large \(Y\), the prime pairs being counted survive all these exclusions.

To bound \(J\), take the product \(J_0=\prod_{\ell\le D^\kappa}(1+h(\ell))\) over the chosen sieving primes, with a sufficiently small fixed \(\kappa>0\). By [Mertens' theorem in the progression \(1\bmod4\)](https://doi.org/10.1016/0022-314X(74)90032-8),
\[
 J_0\gg (\log D)^2/B(d),\qquad
 B(d)=\prod_{\substack{\ell\mid d\\\ell\equiv1\bmod4}}(1-2/\ell)^{-2}.
\]
This follows from \(\log(1+h(\ell))=4/\ell+O(\ell^{-2})\); removing the primes dividing \(d\) only incurs the displayed factor. Under the product distribution with weights \(h(m)\), the probability of including \(\ell\) is \(g(\ell)\). The mean of \(\log m\) is consequently \(O(1+\log D^\kappa)\), using \(\sum_{\ell\le x}\log(\ell)/\ell=O(1+\log x)\), which follows by partial summation from Chebyshev’s bound. Choose \(\kappa\) so at least half the total product weight lies on \(m\le D\), by Markov's inequality. Then \(J\ge J_0/2\), uniformly in \(d\).

## Summation and the joint period

For \(U=2(\log Y)^4\) and \(r_2(d)=\#\{\alpha\in\mathbb Z[i]:\operatorname N\alpha=d\}\), one has \(\sum_{d\le U}r_2(d)B(d)/d=O(1+\log U)\). Indeed \(r_2(d)/4\) is multiplicative; its prime-power values are \(j+1\) at split primes, one for even \(j\) and zero for odd \(j\) at inert primes, and one at 2. Majorizing the positive sum by the Euler product up to \(U\) gives factors \(1+2/\ell+O(\ell^{-2})\) at split primes and \(1+O(\ell^{-2})\) at inert primes, with a bounded factor at 2. The same Mertens estimate gives the bound.

The summed area bound is therefore \(O(Y(1+\log U)/(\log Y)^2)\), and the disk errors summed over \(O(U)\) possible Gaussian cofactors are \(O(U(Y^{1/2}D^6+D^8))\), smaller. Thus the exceptions among *all* primes congruent to \(1\bmod4\) number \(O(Y\log\log Y/(\log Y)^2)\). The [Chebotarev prime counting asymptotic](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf#page=6) for the fixed positive-density set leaves \(L\gg_{\mathcal Q}Y/\log Y\). Each selected point order divides its group order. Consequently each prime power appearing in their least common multiple is at most \(2Y\) and is supported at a prime at most \(Z\). This gives \(\log M\le Z\log(2Y)=o(L)\), proving \(2^L>4M\). It also proves termination of the finite search for a suitable packet without requiring a computable threshold for the asymptotic. It does not compute a defining parameter pair or implement the global exclusion step.

The standard-library replay checks the exact local residue fractions, the diagonalization of the finite weight quadratic form, and small Gaussian norm lists. These are finite checks; the estimates and the packet inequality are proved above.
