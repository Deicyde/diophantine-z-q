# The generator of the full descent line has first component supported on J

For $D=n$ and $nk$, the full solution space of (2.2) is a line.
Its nonzero vector has first component the characteristic vector
of $J$, so $d(a)=j$.

**Proof sketch.** The nonzero reduced solution is
$(a_1,b_1,a_2,b_2)=(1,1,0,0)$. For a first-star leaf $p$,
$c_p=1+y_p$, since its degree is one and any contribution from $K$
vanishes by $[k/p]=0$. The inserted label is
$a_\ell=1+(1+y_p)+y_p=0$. For a present second-star leaf $q$,
$c_q=[j/q]=0$ and $a_2=b_2=0$, giving $a_\ell=0$. If that leaf is
absent, the inserted label is $a_2=0$ by the inserted row.

## Depends on

- [The two twist parameters](twist-parameters.md)
- [The descent system (2.2)](../kummer/system.md)

## Proof depends on

- [The nonzero reduced solution](reduced-system.md)
- [The bijection lifting the line](lift-solutions.md)
- [The leaf rules](original-leaves.md)
- [Constant labels on each star](inserted-rows.md)

## Sources

- [First-component support of the nonzero full solution](https://arxiv.org/html/2611.16130v2#S2.p17.1)
