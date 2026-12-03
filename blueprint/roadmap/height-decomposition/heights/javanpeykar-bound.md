# Von Känel's bound for the height of J₁(N)

The *von Känel statement* is the following assertion. Let $N\ge1$ be an integer, $E_j$ a fixed
Weierstrass model over $\mathbb Q(j)$ of the elliptic curve with $j$-invariant $j$, $x$ its
$x$-coordinate and $P$ a point of order $N$ of $E_j$ over an algebraic closure of $\mathbb Q(j)$. A
*model of $X_1(N)$* over $\mathbb Q$ is a proper smooth geometrically connected integral curve over
$\mathbb Q$ whose function field is isomorphic to $\mathbb Q(j)(x(P))$. Let $J$ be a Jacobian, with
its Abel–Jacobi map at a rational point, of such a model, and $h$ a stable Faltings height of $J$,
in the sense of the [introduction](README.md), with semistable reduction read on the fibres over an
algebraic closure of the residue fields. Then $h\le17\cdot10^3N^{12}$.

It is a published statement: the printed theorem, or a direct instance of it that needs no argument.
The project's reading standard does not count it as published yet; the list of open statements
(docs/one-proof/OPEN.md) records what is missing. It is the second of the three bounds of Lemma 4.1
of von Känel's paper, the one for $J_1(N)$, with the stable height $h_F$ of its §2.1, built from the
Néron model over a field where the abelian variety has semistable reduction, with the metric
$(i/2)^g\int\alpha\wedge\overline\alpha$ and $h_F(0)=0$; the bounds for $J_0(N)$ and $J(N)$ are not
asserted. The paper takes the curves over $\overline{\mathbb Q}$ and
$J(\Gamma)=\operatorname{Pic}^0(X(\Gamma))$, and notes that the stable height makes
$h_F(\operatorname{Pic}^0(X))$ well defined; the statement takes models over $\mathbb Q$,
characterized by their function fields, with the Albanese form of the Jacobian, which restricts when
it applies and does not strengthen it. Von Känel proves the lemma from Javanpeykar's Theorem 1.1.1,
the bound for curves with a Belyi map, and the index and genus formulas of Diamond and Shurman,
through his (4.2). His proof leaves implicit that Javanpeykar's height has the normalization of
§2.1, which a reading of Javanpeykar's definitions confirms. The printed proof of Javanpeykar's
theorem has three non-routine gaps (pp. 111, 114–115 and 119–122), whose repairs are unprinted.
Under the project's reading standard the authors' copy, arXiv:1310.7263v2, counts as the text: its
Lemma 5.2 matches the statement, but it lacks the details of the proof on p. 9 of the version of
record, so the proof is not yet read as complete in a lawful copy; an audit of the proof in arXiv v2
is pending. The version of record is openly licensed (CC BY 4.0), and the count by precise citation
rests on its text; the copy of it that the readings used was fetched against the host's robots rule
and is not cited. Javanpeykar's theorem thus implies the statement mathematically, which is not
proved here; the statement covers only $J_1(N)$ and does not imply Javanpeykar's. With the existence
of Néron models, Faltings' invariance of the height of a semistable Néron model under extension of
the base field and the semistable reduction theorem, it gives the bound $13\cdot10^6N^{12}$ for the
stable Faltings height of a Jacobian of positive dimension that the proof uses, and that step is
proved here. It is a hypothesis, not proved here.

## Depends on

None.

## Sources

- [von Kanel bound](../../../sources/height-decomposition-locators.md#von-kanel-bound)
