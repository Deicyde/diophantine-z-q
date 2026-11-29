import ZInQKernel.Contrib.OneProof.HRankV1.Assembly
import ZInQKernel.OneProof.Main

set_option autoImplicit false

/-!
# hRank V1, Phase 1: signatures and axioms of the assembly (draft only)

Not part of any landing set. For the fold: the full signatures of `poleCompleteness_of_rows` and
`hRankV1Target_of_rows`, the types of the rows they take, the signature of the frozen target, and
the axioms of the new declarations of `NewformOfBCDT.lean`, `CarayolAbstract.lean` and
`Assembly.lean`.
-/

#check ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows
#check @ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows
#print ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows
#check ZInQ.Manuscript.PoleS12.HRankV1.hRankV1Target_of_rows
#check @ZInQ.Manuscript.PoleS12.HRankV1.hRankV1Target_of_rows

#check @ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted
#check @ZInQ.Manuscript.PoleS12.HRankTwist.GZThm73NonTorsionAtLevel
#check @ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTProp212a
#check @ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec56a
#check @ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae
#check @ZInQ.Manuscript.PoleS12.HRankTwist.Local.ALThm3
#check @ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec41Rem2
#check @ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2
#check @CarayolRefold.CarayolThmAFrob
#check @ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine
#check @ZInQ.Manuscript.PoleS12.CasselsTatePairingCurves
#check @ZInQ.Manuscript.PoleCompleteness
#check @ZInQ.Manuscript.PoleS12.HRankV1.HRankV1Target

#check @ZInQ.OneProof.frozenTarget
#check ZInQ.OneProof.frozenTarget

#print axioms ZInQ.Manuscript.PoleS12.HRankV1.bcdtThmAPrinted_original
#print axioms ZInQ.Manuscript.PoleS12.HRankV1.newformOfBCDT_of_printed
#print axioms ZInQ.Manuscript.PoleS12.HRankV1.newformOfBCDT_holds
#print axioms ZInQ.Manuscript.PoleS12.HRankV1.CarayolAsm.mapGL
#print axioms ZInQ.Manuscript.PoleS12.HRankV1.CarayolAsm.mapRep
#print axioms ZInQ.Manuscript.PoleS12.HRankV1.CarayolAsm.mapRep_mat
#print axioms ZInQ.Manuscript.PoleS12.HRankV1.CarayolAsm.irreducible_map
#print axioms ZInQ.Manuscript.PoleS12.HRankV1.CarayolAsm.algebraMap_mem_closure_range
#print axioms ZInQ.Manuscript.PoleS12.HRankV1.CarayolAsm.coeffField_eq_coefficientField
#print axioms ZInQ.Manuscript.PoleS12.HRankV1.CarayolAsm.numberField_coeffField
#print axioms ZInQ.Manuscript.PoleS12.HRankV1.CarayolAsm.isIntegral_of_eq_coeffN
#print axioms ZInQ.Manuscript.PoleS12.HRankV1.CarayolAsm.emb_coeffN
#print axioms ZInQ.Manuscript.PoleS12.HRankV1.CarayolAsm.emb_mem_Kprime
#print axioms ZInQ.Manuscript.PoleS12.HRankV1.carayolAbstract_holds
#print axioms ZInQ.Manuscript.PoleS12.HRankV1.hRankV1Target_of_rows
#print axioms ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows
#print axioms ZInQ.OneProof.frozenTarget
