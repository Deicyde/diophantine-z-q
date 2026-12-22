# The frozen target

[BoundedIntegerPolynomial.lean](BoundedIntegerPolynomial.lean) states the repository's original formal
target: a single integer polynomial in 292,890,231,905 variables, of total degree below `2↑↑7` and with
coefficients below `2↑↑8`, whose rational zeros project onto exactly the integers. It is unproved: its
proof is `sorry`, and nothing imports it.

The file came from the accepted helper snapshot (`lean/Frozen/`, integration 31) and must keep its bytes:
its SHA-256 is `0889579ae56e75eca811af520eb4e18c9f697e163db408771b93fdbc651a95b9`.
[scripts/check_target.py](../../scripts/check_target.py) checks that digest and that `ZInQ.FrozenTarget` in
`src/ZInQKernel/Target.lean` states it token for token.

The proved bounded statement of the Lean proof, `ZInQ.Bounds.target` in
[comparator/challenge.lean](../../comparator/challenge.lean), has fewer variables but far larger degree and
coefficient bounds, so neither statement implies the other.
