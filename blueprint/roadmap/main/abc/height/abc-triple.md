# A degree-eight abc triple from a reduced fraction

Let $x=a/b$ be in lowest terms with $b>0$, let $X=\max(|a|,b)$,
and assume $G(x)\ne0$ for $G(T)=(T^2-1)(T^2-9)(T^2-25)$.
Put $U=a+b$, $V=2b$, and

$$A=U^2(4V^2-U^2)^3,\qquad C=27V^8,\qquad B=C-A.$$

Then $A,B,C$ are nonzero, $\gcd(|A|,C)$ divides $27\cdot2^8$, and
$\max(|A|,|B|,C)\ge c_1 X^8$ for an absolute $c_1>0$. Moreover,

$$B=(U^2-V^2)^2\,Q,\qquad Q=U^4-10U^2 V^2+27V^4.$$

**Proof sketch.** Expand the identity and use
$Q=(U^2-5V^2)^2+2V^4>0$. The factors of $U(4V^2-U^2)(U^2-V^2)$
are, up to sign, the five distinct linear factors of $b^6G(a/b)$
with roots $-5,-3,-1,1,3$. Since $A\equiv-a^8\bmod b$,
$\gcd(A,b)=1$. If $|a|\le 8b$, use $C$ for the lower bound.
Otherwise $|U|\ge 7|a|/8$ and $|2V\pm U|\ge 3|a|/8$, so
$|A|\ge (7/8)^2(3/8)^6X^8$.

## Depends on

- [The split sextic](sextic.md)

## Sources

- [Project argument for the height estimate in Proposition 3.1](../../../../sources/bhargava-burungale.md#sextic-height)
