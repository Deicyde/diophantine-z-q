import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0Mid

/-! # Rank 10, `b′` at `P₀`: `hβK_holds` (BP0HbK), b′'s `bLoc0_oldΔ` at `P₀`; pointwise at the base
via `eLoc_stageCoef`. PROVED. -/
noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.CoefModules ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (ghomComp)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (coefGHom coefGHom_tmul bcConditions)
open ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota (coefN_tmul coefNInv_eq_of)
attribute [local instance] ZInQ.Manuscript.RC.LambdaCoef.levTop ZInQ.Manuscript.RC.LambdaCoef.continuousSMul_lev
  ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP.fibAlg0 levG_continuousConstSMul famMglob_smulComm famMloc_smulComm

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {Fam : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q} (P : StagedPresentation C D Fam 0 Ψ)
  (hFull : ∀ n : ℕ, FullTorsion C.K P.Pk ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (h₁ : P.Pk ⊆ P.S₀ (n + 1))

open scoped Classical in
/-- `HβK` with the place written through `P.hS` (same proposition by proof irrelevance). PROVED. -/
theorem hβK_aux (v₀ : Places C.K (P.S₀ (n + 1))) (hv : v₀.1 ∈ P.Pk) (i : ℤ) (y) :
    (bLoc P hFull n h₁ ⟨v₀.1, P.hS (n + 1) v₀.2⟩ : GHom (LmdOld P n h₁ v₀) (LstOld P n v₀)).f i i rfl
      ((natHom (oldPairMap (hlocP P n) v₀)).f i i rfl
        (((ZInQ.Contrib.OneProof.Ms3StageInverseD2.oldΔ C.K h₁ (Rz (n + 1)) _
          (ZInQ.Contrib.OneProof.Ms3StageInverseD1.kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1))).i
            ⟨v₀.1, hv⟩).f i i rfl y)) =
      ((ZInQ.Contrib.OneProof.Ms7Mx.E4.coefModTLoc P hFull (n + 1) (hh0 (Fam := Fam)) (h₁.trans (P.hS (n + 1)))
        v₀.1).bc (ZInQ.Contrib.OneProof.Ms7Mx.E4.fib0_algebraMap (n + 1)) (ZInQ.Contrib.OneProof.Ms7Mx.E4.fib0_t (n + 1))).f
        i i rfl ((MsHeegnerStages.bcHom (Rz (n + 1)) (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerConditionι
          ((Ecurve ℓ).baseChange C.K) hFull v₀.1)).f i i rfl y) := by
  revert y
  dsimp only [ZInQ.Contrib.OneProof.Ms3StageInverseD2.oldΔ, oldCondNew,
    ZInQ.Contrib.OneProof.Ms3StageInverseD1.kummerCondsMod, bcConditions,
    ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerLocalConditions, ghomComp]
  intro y
  change (bLoc P hFull n h₁ ⟨v₀.1, P.hS (n + 1) v₀.2⟩ : GHom (LmdOld P n h₁ v₀) (LstOld P n v₀)).f i i rfl
    ((natHom (oldPairMap (hlocP P n) v₀)).f i i rfl ((natHom (oldPairMap
      (fun (w : Places C.K P.Pk) (g : Gloc C.K w.1) => locMap_compat C.K h₁ w.1 g) (⟨v₀.1, hv⟩ : Places C.K P.Pk))).f i i rfl
    ((coefGHom (Rz (n + 1)) _).f i i rfl ((MsHeegnerStages.bcHom (Rz (n + 1)) _).f i i rfl y)))) = _
  generalize (MsHeegnerStages.bcHom (Rz (n + 1)) (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerConditionι
    ((Ecurve ℓ).baseChange C.K) hFull v₀.1)).f i i rfl y = z
  refine coefNInv_eq_of (Rz (n + 1)) _ _ i _ _ ?_
  cases i with
  | negSucc m => exact Subsingleton.elim (α := PUnit) _ _
  | ofNat m => induction z using TensorProduct.inductionOn with
    | tmul b c =>
      simp only [ZInQ.Contrib.OneProof.Ms7Mx.E4.ModTHom.bc_f_tmul, coefN_tmul, coefGHom_tmul, map_smul]
      exact congrArg (b • ·) (Subtype.ext (funext fun σ => eLoc_stageCoef P hFull n h₁ _ _))
    | add x x' hx hx' =>
      refine ((congrArg _ (LinearMap.map_add _ x x')).trans (LinearMap.map_add _ _ _)).trans
        ((congrArg₂ (· + ·) hx hx').trans ((congrArg _ ((congrArg _ (LinearMap.map_add _ x x')).trans
          (LinearMap.map_add _ _ _))).trans (LinearMap.map_add _ _ _)).symm)

/-- **The Kummer-place square for `bLoc`.** PROVED. -/
theorem hβK_holds : HβK P hFull n h₁ := fun v₀ hv i y => hβK_aux P hFull n h₁ v₀ hv i y

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0
