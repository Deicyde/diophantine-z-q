# The reduced descent system has one nonzero solution

For each of $D=n$ and $nk$, the reduced matrix and diagonal data are
$$\overline A=\begin{pmatrix}1&1\\0&0\end{pmatrix},\qquad
\overline y=(1,1),\qquad \overline z=(0,1).$$
The solution space is the line with nonzero solution
$(a_1,b_1,a_2,b_2)=(1,1,0,0)$.

**Proof sketch.** The cross entries and the zero row sums give
$\overline A$. The first matrix equation gives
$b_1=a_1+a_2$ and $b_2=0$. The second row of the other equation
gives $b_2+a_2=0$. The first row of that equation then holds.

## Depends on

- [The aggregated system](aggregate-rows.md)

## Proof depends on

- [The cross entries](cross-entries.md)
- [The supplementary bits](supplementary-bits.md)

## Sources

- [The matrix in (2.3)](https://arxiv.org/html/2611.16130v2#S2.p16.1)
- [Solving the reduced equations](https://arxiv.org/html/2611.16130v2#S2.p17.1)
