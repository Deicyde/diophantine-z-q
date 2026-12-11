# Degree and coefficient bounds for the specified polynomial

Assume the catalogue bound (a theorem of the progressions chapter) and the node bound: the node
list of the universal halting circuit has at most $125{,}307$ additions and at most $98{,}361$
multiplications (a finite check proved in the compiler chapter). Let the program literal satisfy
$|c_3|<2^{2^{24}}$ (as it does, by the size of the program literal). Then
$$\deg P_*\le(T+1)^{2048},\qquad|[X^\alpha]P_*|\le\|P_*\|_1\le2^{(T+1)^{2048}}\ \text{ for every monomial }X^\alpha .$$

**Proof sketch.** $B=T+1$ is admissible, so the recipe heights give
$\mathrm{Maj}_{T+1}(256,[\![\mathtt{integers}]\!])$: degree at most $(T+1)^{8\cdot256}$ and norm at most
$2^{(T+1)^{2048}}$. By the witness accounting $P_*$ is $[\![\mathtt{integers}]\!]$ with its
variables $X_0,\dots,X_{292890231904}$ kept and nothing replaced, so it has the same degree
and coefficients. Each coefficient is bounded by the $\ell^1$ norm.

## Depends on

- [The specified polynomial](../../../compiler/recipe-translation/literal-polynomial.md)
- [The prescribed fixed constants](../../constants/fixed-constants.md)
- [The catalogue bound](../../../main/statements/catalogue-bound.md)
- [Node statistics of the halting circuit and the power template](../../../compiler/natural/universal/halting-node-check.md)

## Proof depends on

- [The cutoff is an admissible bound](admissible-cutoff.md)
- [Recipe heights](recipe-heights.md)
- [Witness accounting of the specified polynomial](../../../compiler/recipe-translation/witness-accounting.md)
- [Elementary estimates for the coefficient norm](../norms/l1-norm-estimates.md)

## Sources

- [Section 12.1 syntax heights](../../../../sources/size-locators.md#section-121-syntax-heights)
- [Companion size proof](../../../../sources/size-locators.md#companion-size-proof)
