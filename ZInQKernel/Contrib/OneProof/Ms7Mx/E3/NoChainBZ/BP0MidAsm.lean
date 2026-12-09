import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0Mid
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0Bij

/-!
# Rank 10, b′ at `P₀`: the middle map `bpMid` (BP0MidAsm)

`bpMid : selCx MdM ⟶ selCx (fibData StSel)` from BP0Mid's components, bijective in every degree and a
quasi-isomorphism (b′'s BPAsm pattern). The pointwise squares `HβK` / `HSq` are named hypotheses until their modules
land; main's Kummer-branch bijectivity is BP0Bij's `oldCondP_bc_bijective`. Kinds: definition, PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.CoefModules ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota (gLamQI_one_of_bijective quasiIso_of_gLamQI_one)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {Fam : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q} (P : StagedPresentation C D Fam 0 Ψ)
  (hFull : ∀ n : ℕ, FullTorsion C.K P.Pk ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (h₁ : P.Pk ⊆ P.S₀ (n + 1)) [Fintype (Places C.K (P.S₀ (n + 1)))] [Fintype P.ι]
  (hβK : HβK P hFull n h₁) (hsq : HSq P hFull n h₁)

/-- **`b′_P₀`'s middle map** `bpMid : selCx MdM → selCx (fibData StSel)`. Definition. -/
def bpMid : GHom (selCx (MdM P hFull n h₁)) (selCx (ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP.fibData (StSel P n))) :=
  StageSupport.selHom (bG P hFull n h₁) (bU P hFull n h₁) (bL P hFull n h₁)
    (fun i a => bL_res P hFull n h₁ i a) (fun i u => bL_ι P hFull n h₁ hβK hsq i u)

/-- **`bpMid` is bijective in every degree.** PROVED. -/
theorem bpMid_bijective (hpl : Function.Injective P.pl) (i : ℤ) :
    Function.Bijective ((bpMid P hFull n h₁ hβK hsq).f i i rfl) := by
  have e : ⇑((bpMid P hFull n h₁ hβK hsq).f i i rfl) = Prod.map ((bG P hFull n h₁).f i i rfl)
      (Prod.map ((bU P hFull n h₁).f i i rfl) ((bL P hFull n h₁).f (i - 1) (i - 1) rfl)) := rfl
  rw [e]
  exact (bG_bijective P hFull n h₁ i).prodMap ((bU_bijective P hFull n h₁ hpl (fun v₀ hv i =>
    oldCondP_bc_bijective P hFull n _ v₀ hv i) i).prodMap (bL_bijective P hFull n h₁ hpl (i - 1)))

/-- **`bpMid` is a quasi-isomorphism.** PROVED. -/
theorem bpMid_quasiIso (hpl : Function.Injective P.pl) : QuasiIso (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC (bpMid P hFull n h₁ hβK hsq)) :=
  quasiIso_of_gLamQI_one _ (gLamQI_one_of_bijective _ (bpMid_bijective P hFull n h₁ hβK hsq hpl))

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0
