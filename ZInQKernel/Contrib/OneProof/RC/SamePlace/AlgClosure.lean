import ZInQKernel.Contrib.OneProof.RC.WitnessSpec.CurveAtPlace
import ZInQKernel.Contrib.OneProof.RC.PMGeometry.Evaluation
import ZInQKernel.Contrib.RC53Assist.GlobalTrace.GoodReductionReading

/-! # `ResidueAt v` is an algebraic closure of `𝔽_ell` (rc-same-place2, item 7, R-C's cheap part)

For every Frobenius place `v` at `ell`, the residue field `PMGeometry.ResidueAt v` (with the tree's
`Algebra (ZMod ell)` instance `FrobeniusPlace.valuationResidue_algebra`) is an algebraic closure of
`ZMod ell`: the RC53Assist theorem `GlobalTrace.isAlgClosure_residueField_place` (a place of the
algebraic closure of `ℚ` has residue field algebraic over `𝔽_p` and algebraically closed),
applied to the valuation subring of `v`. This is ingredient (3) of the open bridge from
`HCMV21.EnhancedClasses` to `ssPoint` (D9), whose statements assume `[IsAlgClosure (ZMod q) k]`.
It is stated as a theorem, not a global instance. Provenance: wiring of a proved tree result. -/

set_option autoImplicit false

noncomputable section

namespace ZInQ.Manuscript.RC.SamePlace

open ZInQ.Manuscript.RC.WitnessSpec ZInQ.Contrib.ChebFD.C10

/-- **`ResidueAt v` is an algebraic closure of `ZMod ell`.** -/
theorem isAlgClosure_residueAt {ell : ℕ} [Fact ell.Prime] {g : GQ} (v : FrobeniusPlace g ell) :
    IsAlgClosure (ZMod ell) (PMGeometry.ResidueAt v) :=
  ZInQ.Contrib.RC53Assist.GlobalTrace.isAlgClosure_residueField_place Fact.out
    v.valuationRing.valuation.valuationSubring

end ZInQ.Manuscript.RC.SamePlace

#print axioms ZInQ.Manuscript.RC.SamePlace.isAlgClosure_residueAt
