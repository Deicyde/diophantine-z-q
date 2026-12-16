# A logarithmic height bound for the six contacts from abc

Let $\mathcal C=\{0,-15,-20,-24,-30,-60\}$. Let $S$ be a finite set of
primes containing every prime at most $324$. Write $R_S=\prod_{p\in S}p$.
For $u\in\mathbb Q\setminus\mathcal C$, let $M_S(u)$ be the product of
the primes $p\notin S$ for which some $u-c$ has positive odd $p$-adic
valuation with $c\in\mathcal C$.

If $K\ge1$ is a multiplier for *abc* at $\epsilon=1/31$, then
$$h(u)\le 2\log K+600+\log R_S+\log M_S(u).$$
In particular, with $A=2\log K+601+\log R_S$, we have
$h(u)\le A M_S(u)^{24}$ for all $u$ outside the contacts.

**Proof sketch.** Write $u=a/b$ in lowest terms with $b>0$, and
$m=\max(|a|,b)$. Use the binary forms
$$\begin{aligned}
F_h&=a(a+15b)(a+20b)(a+24b)(a+30b)(a+60b),\\
G_h&=7a^2+300ab+3600b^2,\\
L_h&=(a^2-60ab-1800b^2)(13a^2+480ab+3600b^2)
      (11a^2+600ab+7200b^2).
\end{aligned}$$

### Form a positive primitive triple

The identity $97200F_h^2+L_h^2=G_h^6$ follows by expanding the three
integer polynomials. The discriminants of the quadratic factors of
$L_h$ are $10800$, $43200$ and $43200$, all nonsquares. The excluded
contacts are exactly the zeros of $F_h$ for $b>0$. For the height
bound use
$$13(2G_h-a^2-b^2)=(13a+300b)^2+3587b^2.$$
Thus $G_h\ge m^2/2$ and all three terms of the identity are positive.
Divide by $d=\gcd(97200F_h^2,G_h^6)$ to obtain a coprime triple.

The cancellation identities show that $\gcd(|F_h|,G_h)$ divides both
$3a^7$ and $2^{10}3^85^6b^7$. Coprimality of $a,b$ bounds this gcd by
$2^{10}3^95^6<2^{46}$. Prime by prime,
$d\le 97200\gcd(|F_h|,G_h)^6<2^{293}$. The largest term after dividing
is therefore at least $m^{12}/2^{300}$.

### Bound the radical by the odd contact support

For $p\notin S$, if $p\mid F_h$ then $p\nmid b$. At most one
linear factor of $F_h$ is divisible by $p$ because all nonzero
contact differences have absolute value at most $60$. Its valuation
is $v_p(u-c)$. Consequently the product of the primes having odd
valuation on $F_h$ divides $R_S M_S(u)$. For a nonzero integer $n$,
$\operatorname{rad}(|n|)^2$ divides $|n|$ times the product of its
odd-valuation primes. Hence
$$\operatorname{rad}(|F_h|)\le 2^{18}m^3\sqrt{R_S M_S(u)},$$
using $|F_h|\le2^{36}m^6$.

Also $G_h\le 2^{12}m^2$, $|L_h|\le2^{36}m^6$ and
$\operatorname{rad}(97200)=30<2^5$. All primes of the primitive
triple divide $97200 F_h L_h G_h$. Its radical is at most
$2^{71}m^{11}\sqrt{R_S M_S(u)}$.

### Apply the one instance of abc

At exponent $32/31$, the bound gives
$$m^{20/31}\le 2^{300+71(32/31)}K(R_S M_S(u))^{16/31}.$$
Take logarithms, use $\log 2<1$ and enlarge the coefficients of the
nonnegative $\log K$, $\log R_S$ and $\log M_S(u)$ to $2$, $1$ and $1$.
The numerical term is less than $600$. Finally $M_S(u)\ge1$ and
$\log M_S(u)\le M_S(u)^{24}$.

## Depends on

- [The instance of abc over the rationals](../abc/height/abc-bound.md)

## Proof depends on

- [Cancellation of the two forms](../j-form/cancellation-bound.md)
- [The radical bound using odd valuations](../abc/height/radical/radical-parity.md)

## Sources

- [The six-contact convention](../../statements/six-contact-estimate.md)
- [The degree-twelve polynomial identity in the proof of Theorem 4.1](../../../sources/manuscript.md#theorem-41)
- [The OpenAI uniform abc bound](../../../sources/openai-diophantine-results.md#the-abc-supplier)
