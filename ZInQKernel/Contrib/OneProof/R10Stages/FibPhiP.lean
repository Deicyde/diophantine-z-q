import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BPK

/-!
# The chain `fibPhi`: `T/2^s` read in `E(K_{S'})` along `S ⊆ S'`

Manuscript `diophantine_zq.tex`, the fibre class of the Kummer cycle (tex 3912–3918): the reading of the
level-`s` Tate coefficients `T/2^s = ℤ/2^s ⊗ E(K_S)[2^s]` as points of `E(K_{S'})`, `b ⊗ l ↦ b · l`, along a
support inclusion `S ⊆ S'` (the generic analogue of the no-chain BPK's `fibPhi`, which is read along
`S ⊆ N.S₀ (t+1)`).

* **`ptLP`** (abbreviation) with `ptLP_kill`, `ptLP_add`, `ptLP_zsmul`;
* **`fibPhiPBil`**, **`fibPhiP`** (definitions) with `fibPhiPBil_apply`, `fibPhiP_equiv`, `fibPhiP_smul`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.R10Stages.ChainP0

open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Contrib.CloudB3E2.NormCochain
open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.Ms2Heegner
open ZInQ.Manuscript.RC.LambdaCoef (Lev levTop continuousSMul_lev)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod)

attribute [local instance] levTop continuousSMul_lev

section FibPhiP

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {S S' : Set (HeightOneSpectrum (𝓞 C.K))}
  (hSS : S ⊆ S') (t : ℕ)

/-- A point of `E(K_S)[2^s]` read in `E(K_{S'})`. Abbreviation. -/
abbrev ptLP (l : Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) :
    PtS C.K S' ((Ecurve ℓ).baseChange C.K) :=
  ptMap hSS ((Ecurve ℓ).baseChange C.K) (l : PtS C.K S ((Ecurve ℓ).baseChange C.K))

theorem ptLP_kill (l : Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) :
    2 ^ (t + 1) • ptLP hSS t l = 0 := by
  unfold ptLP
  rw [← map_nsmul]
  have h := congrArg Subtype.val (tors_kill (S₀ := S) ((Ecurve ℓ).baseChange C.K) (t + 1) l)
  rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h
  rw [h, map_zero]

theorem ptLP_add (l l' : Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) :
    ptLP hSS t (l + l') = ptLP hSS t l + ptLP hSS t l' := by
  unfold ptLP
  rw [AddSubgroup.coe_add, map_add]

theorem ptLP_zsmul (r : ℤ) (l : Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) :
    ptLP hSS t (r • l) = r • ptLP hSS t l := by
  unfold ptLP
  rw [AddSubgroup.coe_zsmul, map_zsmul]

/-- The bilinear form `(b, l) ↦ b · l` with values in `E(K_{S'})`. Definition. -/
def fibPhiPBil : Rz (t + 1) →+ Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1) →+
    PtS C.K S' ((Ecurve ℓ).baseChange C.K) :=
  AddMonoidHom.mk' (fun b => AddMonoidHom.mk'
      (fun l => (nu (t + 1) b).val • ptLP hSS t l)
      (fun l l' => (congrArg (fun P => (nu (t + 1) b).val • P) (ptLP_add hSS t l l')).trans
        (nsmul_add _ _ _)))
    (fun b b' => AddMonoidHom.ext fun l =>
      (congrArg (fun a : ZMod (2 ^ (t + 1)) => a.val • ptLP hSS t l)
        (map_add (nu (t + 1)) b b')).trans ((vsmul (t + 1) _ (ptLP_kill hSS t l)).map_add _ _))

theorem fibPhiPBil_apply (b : Rz (t + 1)) (l : Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) :
    fibPhiPBil hSS t b l = (nu (t + 1) b).val • ptLP hSS t l :=
  rfl

/-- **`T/2^s` read in `E(K_{S'})`**: `b ⊗ l ↦ b · l` (the chain `fibPhi`). Definition. -/
def fibPhiP : LevMod C.K S ((Ecurve ℓ).baseChange C.K) (t + 1) →+
    PtS C.K S' ((Ecurve ℓ).baseChange C.K) :=
  (TensorProduct.liftAddHom (fibPhiPBil hSS t) (fun r b l => by
      have e1 : (nu (t + 1) (r • b)).val • ptLP hSS t l = r • ((nu (t + 1) b).val • ptLP hSS t l) :=
        (congrArg (fun a : ZMod (2 ^ (t + 1)) => a.val • ptLP hSS t l)
          (map_zsmul (nu (t + 1)) r b)).trans ((vsmul (t + 1) _ (ptLP_kill hSS t l)).map_zsmul _ _)
      rw [fibPhiPBil_apply, fibPhiPBil_apply, e1, ptLP_zsmul, smul_comm])).comp
    (CoefMod.equiv (Rz (t + 1)) 1 (Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1))).symm.toAddMonoidHom

theorem fibPhiP_equiv (b : Rz (t + 1)) (l : Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) :
    fibPhiP hSS t (CoefMod.equiv (Rz (t + 1)) 1 _ (b ⊗ₜ[ℤ] l)) =
      (nu (t + 1) b).val • ptLP hSS t l := by
  unfold fibPhiP
  rw [AddMonoidHom.comp_apply]
  erw [LinearEquiv.symm_apply_apply, TensorProduct.liftAddHom_tmul]
  rfl

theorem fibPhiP_smul (b : Rz (t + 1)) (w : LevMod C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) :
    fibPhiP hSS t (b • w) = (nu (t + 1) b).val • fibPhiP hSS t w := by
  obtain ⟨z, rfl⟩ := (CoefMod.equiv (Rz (t + 1)) 1
    (Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1))).surjective w
  induction z using TensorProduct.inductionOn with
  | tmul b' l =>
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, fibPhiP_equiv, fibPhiP_equiv, map_mul,
      val_mul_nsmul (t + 1) (ptLP_kill hSS t l)]
  | add z z' hz hz' =>
    rw [map_add, smul_add, map_add (fibPhiP hSS t), map_add (fibPhiP hSS t), hz, hz', smul_add]

end FibPhiP

end ZInQ.Contrib.OneProof.R10Stages.ChainP0
