# The equations at original leaves determine the inserted labels

Fix $D=n$ or $nk$, and impose common labels $(a_i,b_i)$ on the
original vertices of each star $i$. If $p$ is a present original
leaf of star $i$, let $\ell$ be its inserted neighbour and put
$c_p=\sum_{q}[q/p]$ over the present original vertices of the
other star $h$. The equations at $p$ hold exactly when
$$a_\ell=a_i+c_p(a_i+a_h)+y_pb_i,\qquad
b_\ell=b_i+c_p(b_i+b_h)+y_pb_i+z_pa_i.$$

**Proof sketch.** In a row with sum zero, a symbol linking $p$ to $q$
multiplies $u_p+u_q$. All same-star original differences vanish.
The unique linked inserted neighbour has coefficient $1$. These
observations solve each row for the corresponding inserted label.

## Depends on

- [The two-star prime configuration](configuration.md)
- [The descent system (2.2)](../kummer/system.md)
- [The two twist parameters](twist-parameters.md)

## Sources

- [Within-star symbols on equal labels](https://arxiv.org/html/2611.16130v2#S2.p15.1)
- [Solving the equations at original leaves](https://arxiv.org/html/2611.16130v2#S2.p16.1)
