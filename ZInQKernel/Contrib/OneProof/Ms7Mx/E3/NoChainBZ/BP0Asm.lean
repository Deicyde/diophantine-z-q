import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0MidAsm
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0SwBc
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0Fib

/-! # Rank 10, `b′` at `P₀`: the assembly (BP0Asm)
`b′_P₀ = plSwitchBc ∘ bpMid`, a quasi-isomorphism with global component `bG`, and the chain-stage glue.
`HβK` / `HSq` are section hypotheses until their modules land. Kinds: definition, PROVED. -/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0

open CategoryTheory ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.CoefModules ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (ghomComp GHom.toCC)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP (selFst fibAlg0)
attribute [local instance] fibAlg0 ZInQ.Manuscript.RC.LambdaCoef.levTop
  ZInQ.Manuscript.RC.LambdaCoef.continuousSMul_lev levG_continuousConstSMul

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {Fam : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q} (P : StagedPresentation C D Fam 0 Ψ)
  (hFull : ∀ n : ℕ, FullTorsion C.K P.Pk ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (h₁ : P.Pk ⊆ P.S₀ (n + 1)) [Fintype (Places C.K (P.S₀ (n + 1)))] [Fintype P.ι]
  (hβK : HβK P hFull n h₁) (hsq : HSq P hFull n h₁)

/-! ### The composition (b′_P₀ envelope) -/

/-- **`b′` at `P₀`**: `bpMid`, then the corrected switch on the fibre. Definition. -/
def bprimeP0 : GHom (selCx (MdM P hFull n h₁))
    (selCx (ZInQ.Contrib.OneProof.MsHeegnerStages.stageFibreData P (n + 1))) :=
  ghomComp (bpMid P hFull n h₁ hβK hsq) (plSwitchBc P (n + 1))

/-- **`b′_P₀` is a quasi-isomorphism.** PROVED. -/
theorem bprimeP0_quasiIso (hpl : Function.Injective P.pl) :
    QuasiIso (GHom.toCC (bprimeP0 P hFull n h₁ hβK hsq)) := by
  have := bpMid_quasiIso P hFull n h₁ hβK hsq hpl
  have := plSwitchBc_quasiIso P (n + 1)
  change QuasiIso (GHom.toCC (bpMid P hFull n h₁ hβK hsq) ≫ GHom.toCC (plSwitchBc P (n + 1)))
  infer_instance

/-- **The global component of `b′_P₀` is `bG`.** PROVED. -/
theorem bprimeP0_fst (i : ℤ) (z : (selCx (MdM P hFull n h₁)).X i) :
    ((bprimeP0 P hFull n h₁ hβK hsq).f i i rfl z).1 = (bG P hFull n h₁).f i i rfl z.1 := rfl

/-! ### The chain-stage glue (fibre-identity line) -/

open ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota (coefN coefN_tmul coefN_coefNInv)

section Coef
variable {A B H M₁ M₂ M₃ : Type} [CommRing A] [CommRing B] [Algebra A B] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [AddCommGroup M₁] [Module A M₁] [DistribMulAction H M₁] [SMulCommClass H A M₁]
  [TopologicalSpace M₁] [DiscreteTopology M₁] [ContinuousAdd M₁] [ContinuousConstSMul A M₁]
  [ContinuousSMul H M₁] [AddCommGroup M₂] [Module B M₂] [DistribMulAction H M₂] [SMulCommClass H B M₂]
  [TopologicalSpace M₂] [ContinuousAdd M₂] [ContinuousConstSMul B M₂] [ContinuousSMul H M₂]
  [AddCommGroup M₃] [Module B M₃] [DistribMulAction H M₃] [SMulCommClass H B M₃] [TopologicalSpace M₃]
  [ContinuousAdd M₃] [ContinuousConstSMul B M₃] [ContinuousSMul H M₃]

/-- `coefN` through a composite identification, read on `1`-cochains (generic). PROVED. -/
theorem cfun_coefN_trans (e : TensorProduct A B M₁ ≃ₗ[B] M₂) (he) (f : M₂ ≃ₗ[B] M₃) (he')
    (w : (MsHeegnerStages.bcCx B (natCx (contCochains A H M₁))).X 1) (g : Fin 1 → H) :
    cfun (n := 1) ((coefN B (e.trans f) he').f 1 1 rfl w) g = f (cfun (n := 1) ((coefN B e he).f 1 1 rfl w) g) := by
  induction w using TensorProduct.inductionOn with
  | tmul b c => rw [coefN_tmul, coefN_tmul]; exact (map_smul f b _).symm
  | add x y hx hy => erw [map_add, map_add]; exact (congrArg₂ (· + ·) hx hy).trans (map_add f _ _).symm
end Coef

open ZInQ.Contrib.OneProof.R10Stages.ChainP0 (fibPhiP) in
open scoped Classical in
/-- **`hbG`**: the fibre class of `b′_P₀`'s global component is `fibPhiP` of the model cochain. PROVED. -/
theorem bprimeP0_hbG (z : (selCx (MdM P hFull n h₁)).X 1) (g : GKS C.K (P.S (n + 1))) :
    ZInQ.Contrib.OneProof.Ms2Heegner.fibCochain1 P (n + 1)
      (selFst ((bprimeP0 P hFull n h₁ hβK hsq).f 1 1 rfl z)) g = fibPhiP (h₁.trans (P.hS (n + 1))) n
        (@id (LevG P n h₁) (cfun (n := 1) (selFst z) (fun _ => g))) := by
  rw [show selFst ((bprimeP0 P hFull n h₁ hβK hsq).f 1 1 rfl z) = (bG P hFull n h₁).f 1 1 rfl (selFst z)
    from bprimeP0_fst P hFull n h₁ hβK hsq 1 z]
  have e : (coefN (MsHeegnerStages.Rz (n + 1)) (fibEG P hFull n h₁) (fibEG_smul P hFull n h₁)).f 1 1 rfl
      ((bG P hFull n h₁).f 1 1 rfl (selFst z)) = selFst z := coefN_coefNInv _ _ _ 1 _
  refine (fibCochain1_eq_fibPhiP P hFull n h₁ (hh0 (Fam := Fam)) _ g).trans ?_
  conv_rhs => rw [← e]
  generalize (bG P hFull n h₁).f 1 1 rfl (selFst z) = w
  refine congrArg (fibPhiP (h₁.trans (P.hS (n + 1))) n) (Eq.trans ?_ (congrArg id (cfun_coefN_trans
    (fibEP P hFull (n + 1) (h₁.trans (P.hS (n + 1))))
    (fibEP_smul P hFull (n + 1) (h₁.trans (P.hS (n + 1))) (hh0 (Fam := Fam))) (levGEquiv P n h₁)
    (fibEG_smul P hFull n h₁) w (fun _ => g))).symm)
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0
