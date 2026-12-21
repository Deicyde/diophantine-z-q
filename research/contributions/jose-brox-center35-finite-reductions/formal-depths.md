# Formal parameters above 2 and 7

We retain the curve and marked point of the [reduction certificate](README.md). Write \(c=-3(7-4\rho)^2\) for the coefficient of \(x\) and use \(t=-x/y\) at the identity. The [exact replay](check_depths.py) applies three ordinary duplications over \(\mathbb Q(\rho)\), checks the curve equation after each, and gives the following initial depths.

| Place | Function | Valuation |
| --- | --- | ---: |
| \(\rho\), with \(v(\rho)=1\) | \(x([2]R)\) | 2 |
| \(\rho\) | \(x([2]R+T)\) | −2 |
| \(\rho\) | \(t([4]R)\) | 3 |
| \(7,\rho\equiv3\) | \(t([8]R)\) | 1 |
| \(7,\rho\equiv-3\) | \(t([8]R)\) | 2 |

For the first place the valuation is \(v_2\) of the norm (the residue degree is one). For a split place at 7 the script clears denominators. If the numerator is \(A+B\rho\), lift the indicated root one digit beyond the valuation of \(A^2-2B^2\); at that precision the local numerator cannot vanish. Finally subtract the valuation of the rational denominator. Translation by \(T\) uses \(x(Q+T)=c/x(Q)\), an immediate chord-and-tangent calculation.

## Consequences at arbitrary multiplicity for these places

For an integral Weierstrass equation, the formal group at the identity has integral group law and invariant differential with leading term \(dt\). Thus its normalized logarithm has linear term \(t\), and its coefficient of \(t^n\) is integral divided by \(n\). If \(v(t)>v(p)/(p-1)\), the inequality \(v_p(n)\le(n-1)/(p-1)\) makes every higher term strictly deeper. The logarithm is then an isometry at zero. Multiplication by an integer keeps this domain by integrality of its power series. The identity \(\log([k]Q)=k\log(Q)\) therefore gives \(v(t([k]Q))=v(t(Q))+v(k)\) for any nonzero integer \(k\) in the given normalization whenever \(Q\) lies in this domain. At any positive depth, multiplication by a unit integer preserves the formal depth by its linear term alone.

- **Above 2:** \(v(2)=2\), so \([4]R\) is in the isometry domain and for \(4\mid m\ne0\) the depth of \([m]R\) is \(3+2v_2(m/4)\). The point \([2]R+T\) is formal of depth one: \(x\) of negative valuation implies formal reduction for this integral equation, and \(v(x)=-2v(t)\) on that neighborhood. If \(m=2u\) with \(u\) odd, then \([m]R+T=[u]([2]R+T)\) has depth one, so translating back gives \(v(x([m]R))=2\).
- **Above 7:** if \(C=[m]R+\epsilon T\) reduces to \(T\), then \(C+T\) is formal and \([8](C+T)=[m]([8]R)\). Every positive integer depth lies in the isometry domain here, and 8 is a unit. The depths of \(C+T\) in the two slots (whenever it reduces formally there) are therefore \(1+v_7(m)\) and \(2+v_7(m)\), respectively, for \(m\ne0\).

These statements recover the indicated depth inputs of the [deck, §6](https://github.com/JoseBrox/diophantine-z-q_fork/blob/5a352fc5522d8fa1cd34c4f5f2505b07e09f4b82/research/contributions/jose-brox/conditional-compact35-20261214/source/papers/conditional_few_variables/alternate_carrier_20261213/gamma_minus_deck_20261212.md#6-the-four-source-functions), not the full leading-unit computations, prepared-place conditions, or height estimates. The package check compares the computed depths against their [receipt](depth-receipt.txt).
