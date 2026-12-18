# Height APIs for the new curve

The generic TauCeti canonical-height module has
`WeierstrassCurve.Affine.Point.abs_canonicalHeight_sub_naiveHeight_le`,
`Point.canonicalHeight_zsmul`, and
`Point.canonicalHeight_eq_zero_iff_isOfFinAddOrder` (the last uses
Northcott finiteness). The canonical height in that file is the
limit of the abscissa height itself, so it corresponds to twice
the canonical height used in (5.9). Check the chosen abscissa
height against the number-field height of the two-coordinate value.
