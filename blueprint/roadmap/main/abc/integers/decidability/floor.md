# A register routine for the floor of a reduced fraction

For integers $a,b$ with $b>0$, a total register routine computes
$\lfloor a/b\rfloor$.

**Proof sketch.** Compute $|a|=bq+r$ with $0\le r<b$. Output $q$ for
$a\ge0$, $-q$ for $a<0$ and $r=0$, and $-q-1$ for $a<0$ and
$r>0$. In each case the output $k$ satisfies $k\le a/b<k+1$.

## Depends on

None.

## Proof depends on

- [Signed integer register routines](../../../../compiler/natural/programs/ir-integer-routines.md)

## Sources

- [Decidability on indices in §6](https://arxiv.org/html/2611.16130v2#S6.p2.1)
