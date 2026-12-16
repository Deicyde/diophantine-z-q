# A qualitative integer polynomial from the six-contact estimate

Assume the coprime positive-integer *abc* bound at $\epsilon=1/31$
and the class-number genus-sum positive-rank implication. There exist
$k\in\mathbb N$ and $P\in\mathbb Z[X,W_1,\ldots,W_k]$ such that
for every $t\in\mathbb Q$,
$$\left(\exists w\in\mathbb Q^k,\ P(t,w)=0\right)
\quad\Longleftrightarrow\quad \exists z\in\mathbb Z,\ z=t.$$

The six-contact height proof yields `ZOverQ.Qualitative.UniformHeight C`
after identifying its logarithmic height, six roots and odd-prime
support with `ratHeight`, `contactSet` and
`contactSupport Mult.S_mul`. Pass this estimate and
`RouteK.Rank.CertifiedRankTYZClRk` to
`ZOverQ.Qualitative.integer_polynomial_of_height_and_rank`.
Its proof rounds $C$ up, derives pole completeness from the rank
input, and uses the resulting bounds for the multiplication and
precision cutoffs in the polynomial projection.

The assembly is available in the pinned external package. The height
adapter, positive-rank proof, and assembly with project imports still
need a Lean check.

## Depends on

- [The instance of abc over the rationals](../abc/height/abc-bound.md)
- [The class-number rank interface](../../rank/certified-rank-tyz-cl-rk.md)

## Proof depends on

- [The six-contact height proof](six-contact-height.md)

## Sources

- [The assembly theorem](https://github.com/nasqret/z-in-q-lean/blob/de33a32dc47dfdb1efa6c70d0b837bc6a5c9a2c6/bounded/IntegerPolynomial.lean#L92)
- [The height interface and pole deduction](https://github.com/nasqret/z-in-q-lean/blob/de33a32dc47dfdb1efa6c70d0b837bc6a5c9a2c6/bounded/QualitativeMultiplication.lean)
- [The direct genus-point argument for the rank input](../abc/square-denominators/genus-point/positive-rank.md)
