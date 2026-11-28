import ZInQKernel.Contrib.OneProof.Y3MilneDischarge.ZeroHomRed
import ZInQKernel.Contrib.OneProof.SmoothNormal.ChainFSA

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open LeafQM LeafQM.AV
open scoped CategoryTheory.Obj
open Y3Buzzard.MilneDischarge

/-!
# The level-three packet without the row `ZeroPreservingIsHomLN`

`Y3Buzzard.MilneDischarge.y3Packet_of_parts_z30_fsa_red` repeats the packet builder of the live
route, `Y3Buzzard.y3Packet_of_parts_z30_fsa`, without its argument
`hmul : ActionMulCompatLN`: the compatibility of the diagonal action with the group law is
supplied by `actionMulCompatLNR` (proved over reduced bases from
`zeroPreservingIsHomLNRed_proof`) at the level-(5,3) frame scheme, which is reduced by
`isReduced_X35`.
-/

namespace Y3Buzzard.MilneDischarge

attribute [local instance] FEC.grp

-- Adapted from ZInQKernel/Contrib/OneProof/SmoothNormal/ChainFSA.lean:82-112 at
-- fbe27312ab9a4788800e9ddc36a3277b05570e61, with the argument hmul removed and
-- `actionMulCompatLNR M Q hLN (isReduced_X35 hB1 hB25 hB23 hT5)` in place of `hmul M Q hLN`.
/-- `Y3Buzzard.y3Packet_of_parts_z30_fsa` without the argument `hmul : ActionMulCompatLN`
(a construction: the packet is data). -/
def y3Packet_of_parts_z30_fsa_red (hB1 : BuzzardThm21Cor23V15')
    (hA1 : Y3QuotientDescent.FiniteSetsInAffines (leafD hB1).A.F.left)
    (hB23 : BuzzardFrameRepNS 3) (hB25 : BuzzardFrameRepTorsor 5) (hSR : SerreRigidityFibreZ30)
    (hB7b : SourceDescent.DescentSmoothRelDimFiniteEtale)
    (hCI : DescentClosedImmersion) (hT5 : TorsionRep 5)
    (hPM : ProperMonoIsClosedImmersion) (hP : ProperLocalOnBase)
    (hG : GeomConnLocalOnBase) (hD : IsGenDescentFin3) : Y3Packet := by
  let M : Moduli35 := moduli35 (moduli5 hB1 hB25) hB23
  let Q : QuotientData M := quotientDataOfLeaves_z30_fsa hB1 hA1 hB25 hB23 hSR fecGeomFibre
  have hLN : IsLocallyNoetherian M.X.left := isLocallyNoetherian_X35 hB1 hB25 hB23
  let D : DescentInput M.X.left Q.Y :=
    descentInputOf M Q (actionMulCompatLNR M Q hLN (isReduced_X35 hB1 hB25 hB23 hT5))
  have hps : IsProper Q.YOver.hom ∧ SmoothOfRelativeDimension 1 Q.YOver.hom :=
    Y_proper_smooth_z30_fsa hB1 hA1 hB25 hB23 hSR fecGeomFibre hT5 hB7b hCI hPM (etale_qX M Q)
  have hYLN : IsLocallyNoetherian Q.Y := isLocallyNoetherian_of_proper_Z30 Q.YOver hps.1
  have hS : SmoothOfRelativeDimension 2 D.b := smooth_b_of_B7b hB7b D hYLN (etale_qX M Q)
  have hrep := rep3 hB25 Q D hP hS hG rfl rfl
    (fun d τ hτ => by
      obtain rfl := eq_of_heq hτ
      exact act_comp_eq (ρA M) Q.kpA d)
    HEq.rfl
  have hsec : D.descP3 ≫ (D.descFEC hP hS hG).F.hom = 𝟙 Q.YOver.left := D.descP3_sec
  have hgen : IsGen 3 (D.descFEC hP hS hG) D.descP3 := by
    have h1 : IsGen 3 (D.descFEC hP hS hG) (D.P3 ≫ D.qA) :=
      (isGen_iff_of_fibre (A := D.descFEC hP hS hG) (A' := D.A) (g := D.qX) (h := D.qA)
        D.hpb (fun a => (D.qA_iotaB a).symm)).1 D.P3_gen
    have h2 : IsGen 3 (D.descFEC hP hS hG) (D.qX ≫ D.descP3) :=
      (congrArg (fun P => IsGen 3 (D.descFEC hP hS hG) P) D.P3_qA).mp h1
    have : Epi D.qX := inferInstance
    exact hD _ (D.descFEC hP hS hG) _ _ D.qX D.descP3 D.finite D.surj inferInstance h2
  exact ⟨Q.YOver, D.descFEC hP hS hG, D.descP3, hsec, hgen, hps.1, hps.2, hrep⟩

end Y3Buzzard.MilneDischarge
