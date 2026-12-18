import ZInQKernel.Contrib.OneProof.PoleS12.SparseDescent
import ZInQKernel.MainGreenTao

/-!
# The bounded polynomial under a sparse-exception hypothesis

These are alternatives to the pointwise analytic route for pole completeness.
The six-contact constant and the arity, degree and coefficient bounds of the
target are unchanged. Neither the height bound nor sparsity is asserted here.
-/

namespace ZInQ.Manuscript.PoleS12.PrimeExtension

/-- An arithmetic criterion requiring no pairing or analytic input. -/
theorem frozenTarget_of_sparse_defect (hH : SixContactMin)
    (hs : SparseLayers {m | Defect m}) : FrozenTarget :=
  exists_bounded_integer_polynomial_defining_integers_of_sixContactMin_poleCompleteness
    hH (pole_of_sparse_defect hs)

/-- With Cassels's pairing only twists with a single divisible primary
summand and no finite part have to be counted. -/
theorem frozenTarget_of_sparse_exceptional (hH : SixContactMin)
    (hc : SelmerTwoPower.CasselsIVThm11Elliptic)
    (hs : SparseLayers {m | Exceptional m}) : FrozenTarget :=
  exists_bounded_integer_polynomial_defining_integers_of_sixContactMin_poleCompleteness
    hH (pole_of_sparse_exceptional hc hs)

end ZInQ.Manuscript.PoleS12.PrimeExtension

#print axioms ZInQ.Manuscript.PoleS12.PrimeExtension.frozenTarget_of_sparse_defect
#print axioms ZInQ.Manuscript.PoleS12.PrimeExtension.frozenTarget_of_sparse_exceptional
