# Testing for an integer in a closed interval

For rational endpoints $a,b$, there is an integer $k$ with $a\le k\le b$
if and only if $a\le\lfloor b\rfloor$. The latter test is decidable
by the register routines.

**Proof sketch.** An integer below $b$ is at most $\lfloor b\rfloor$.
Conversely $\lfloor b\rfloor$ is a witness whenever it is at least
$a$. Compare $a$ with the computed integer viewed as a rational number.

## Depends on

None.

## Proof depends on

- [The floor routine](floor.md)
- [Exact rational comparisons](rational-operations.md)

## Sources

- [Decidability on indices in §6](https://arxiv.org/html/2611.16130v2#S6.p2.1)
