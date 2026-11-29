import ZInQKernel.Contrib.AllContrib
import ZInQKernel.Contrib.OneProof.CasselsIV.RowsFold

/-!
# Co-import and axiom check (draft check only, not for landing)
-/

#print axioms ZInQ.Manuscript.PoleS12.SilvermanRank.poleCompleteness_of_pointHyp_casselsIV
#print axioms ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV

/-- The codomain of Cassels's pairing in `CasselsIV/Row.lean` is `ℚ ⧸ ℤ` by definition. -/
example : ZInQ.Manuscript.SelmerTwoPower.QZ = (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := rfl
