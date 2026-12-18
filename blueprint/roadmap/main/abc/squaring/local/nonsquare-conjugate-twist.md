# The conjugate reduction is the nonsquare quadratic twist

At every place in the specified residue class, $d^\sigma/d$ reduces to a nonsquare in $\mathbb F_p^\times$. The curve $E^\sigma$ is the quadratic twist of $E$ by this nonsquare on reduction.

**Proof sketch.** The equality $dd^\sigma=-3$ gives $d^\sigma/d=-3/d^2$. Quadratic reciprocity gives $(-3/p)=(p/3)=-1$ since $p\equiv2\bmod3$. Twisting $y^2=x^3-d^2x$ by $\theta=d^\sigma/d$ multiplies its coefficient by $\theta^2$, giving the conjugate model.

## Depends on

- [The Gaussian action](gaussian-action.md)

## Proof depends on

- [The split residue class](split-residue-class.md)
- [The norm identity for $d$](../../elliptic-model/descent/integral-basis.md)

## Sources

- [§5.1, Frobenius at primes in the residue class](https://arxiv.org/html/2611.16130v2#S5.SS1.p3.1)
