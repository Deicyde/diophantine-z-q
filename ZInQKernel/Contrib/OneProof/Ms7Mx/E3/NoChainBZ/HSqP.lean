import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0Mid
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0PlSq

/-! # Rank 10, b′ at `P₀`: `hpt_pl` (`eLoc`, `ePl` agree on `urId` in `T/2^s`) and `hsq_holds` (`HSq`). -/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0
open NumberField IsDedekindDomain TensorProduct ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (levTop continuousSMul_lev)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP (fibAlg0)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.ResTower (resEquiv)
open scoped PowerSeries.WithPiTopology

attribute [local instance] levTop continuousSMul_lev fibAlg0 TopRep.distribMulAction
  TopRep.smulCommClass discreteTopology_Rz finite_Rz injective_Rz levG_continuousConstSMul
  famMglob_smulComm famMloc_smulComm famX_smulComm levUr_continuousSMul levUr_continuousConstSMul

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {Fam : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q} (P : StagedPresentation C D Fam 0 Ψ)
  (hFull : ∀ n : ℕ, FullTorsion C.K P.Pk ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (h₁ : P.Pk ⊆ P.S₀ (n + 1))

/-- The inclusion `urId` at a place of the chain. -/
abbrev urIdP (j : P.ι × Bool) := urId (P.hS (n + 1)) (StageRing (n + 1)) (Mcoef C.K (P.S₀ (n + 1))
  ((Ecurve ℓ).baseChange C.K) (n + 1) (P.alphaF (n + 1) (n + 1))) (newPlace (P.place (n + 1) j) (P.hwp (n + 1) j))

/-- **`eLoc` and `ePl` agree on `urId`, in `T/2^s`** (BP0PlSq's `hpt` at `P`). Definition (`Prop`). -/
def HptPl : Prop := ∀ (j : P.ι × Bool) (x : (famX P (n + 1) (n + 1) j).V), @Eq (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1))
    (eLoc P hFull n h₁ (P.place (n + 1) j) (1 ⊗ₜ (resEquiv (locMap C.K (P.S (n + 1)) (P.place (n + 1) j).1)
      (StageRing (n + 1)) (famM P (n + 1) (n + 1))).symm (urIdP P n j x))) (ePl P hFull n h₁ j (1 ⊗ₜ x))

/-- It holds (both sides are `fibEP (1 ⊗ x)`, compared at the base). PROVED. -/
theorem hpt_pl : HptPl P hFull n h₁ := by
  intro j x
  rw [eLoc, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
  rfl

/-- The coefficient comparison commutes with inflation at every unused-prime chain place
of the conductor-one presentation. -/
theorem hsq_holds : HSq P hFull n h₁ := by
  intro j i a
  let w := P.place (n + 1) j
  let hw := P.hwp (n + 1) j
  let M := LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) (n + 1)
  exact plSq (k := Rz (n + 1)) (A := StageRing (n + 1)) (M := M)
    (N := famM P (n + 1) (n + 1)) h₁ (P.hS (n + 1)) w hw
    (famX P (n + 1) (n + 1) j) (urIdP P n j)
    (urId_compat (P.hS (n + 1)) (StageRing (n + 1))
      (Mcoef C.K (P.S₀ (n + 1)) ((Ecurve ℓ).baseChange C.K) (n + 1)
        (P.alphaF (n + 1) (n + 1))) w hw)
    (ePl P hFull n h₁ j) (ePl_smul P hFull n h₁ j)
    (eLoc P hFull n h₁ w) (eLoc_smul P hFull n h₁ w)
    (hpt_pl P hFull n h₁ j) i a

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0
