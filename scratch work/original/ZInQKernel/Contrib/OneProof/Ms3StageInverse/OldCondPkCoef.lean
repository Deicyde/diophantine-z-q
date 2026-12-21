import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.Assembly
import ZInQKernel.Contrib.RC53Assist.CalibrationShape.CalibrationDischarge

/-!
# The coefficient reduction of the local cochains above `2N`

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986: the old conditions above `2N` are
retained; tex 3912–3916, 3933–3938: the coefficient map `T₂E → M_s`) and (5.7c) (tex 5315–5324).

At a place `v` above `2N` (and `h_x = 1`), the stage coefficient map `c : T₂E → M_s`,
`y ↦ 1 ⊗ (y mod 2^s)`, is `G_v`-equivariant, and `M_s ≅ A_s ⊗ E[2^s]`. The `A_s`-linear extension
of the coefficient map on continuous local cochains is therefore an isomorphism in every degree,
by the general reduction criterion on main (`continuousReduction_bijective`).

* `stageTensorEquiv` (definition): `A_s ⊗_ℤ E(K_S)[2^s] ≃ M_s`, `A_s`-linear;
* `stageCoef_eq_tensor` (PROVED): `c y = 1 ⊗ (y mod 2^s)` through it;
* `algebraMap_two_pow_stage` (PROVED): `2^s = 0` in `A_s`;
* **`fullLocalStageReduction_bijective`** (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (TateS Lev projLev levTop continuousSMul_lev HasFullTwoTorsion)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (stageCoefLoc stageCoef famMk stageTors
  continuous_stageCoefLoc stageCoefLoc_smul_Pk stageCoefLoc_apply stageCoef_apply famMk_smul
  smul_famM)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open scoped PowerSeries.WithPiTopology TensorProduct

attribute [local instance] levTop continuousSMul_lev

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (s : ℕ)

/-- `A_s ⊗_ℤ E(K_S)[2^s] ≃ A_s ⊗_ℤ E(K_{S₀ s})[2^s]`, through `stageEquiv` and `stageTors`.
Definition. -/
def stageTensorEquivZ :
    StageRing s ⊗[ℤ] Lev C.K S ((Ecurve ℓ).baseChange C.K) s ≃ₗ[ℤ]
      Acoef s ⊗[ℤ] TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ) :=
  TensorProduct.congr (ZInQ.Manuscript.RC.Limits.stageEquiv s).toAddEquiv.toIntLinearEquiv
    (stageTors P hFull s).toIntLinearEquiv

/-- **`A_s ⊗_ℤ E(K_S)[2^s] ≃ M_s`**, `A_s`-linear. Definition. -/
def stageTensorEquiv :
    StageRing s ⊗[ℤ] Lev C.K S ((Ecurve ℓ).baseChange C.K) s ≃ₗ[StageRing s] famM P s s where
  toFun z := famMk P s (stageTensorEquivZ P hFull s z)
  invFun m := (stageTensorEquivZ P hFull s).symm
    ((ZInQ.Manuscript.RC.CoefModules.CoefMod.equiv (Acoef s) (P.alphaF s s) _).symm
      (show ZInQ.Manuscript.RC.CoefModules.CoefMod (Acoef s) (P.alphaF s s)
        (TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)) from m))
  map_add' z z' := by rw [map_add, ZInQ.Contrib.OneProof.Ms7Mx.E4.famMk_add]
  map_smul' r z := by
    induction z using TensorProduct.inductionOn with
    | tmul a y =>
      rw [TensorProduct.smul_tmul', RingHom.id_apply, smul_famM]
      change famMk P s ((ZInQ.Manuscript.RC.Limits.stageEquiv s (r • a)) ⊗ₜ[ℤ]
          stageTors P hFull s y) =
        (ZInQ.Manuscript.RC.Limits.stageEquiv s r : Acoef s) •
          famMk P s ((ZInQ.Manuscript.RC.Limits.stageEquiv s a) ⊗ₜ[ℤ] stageTors P hFull s y)
      rw [← famMk_smul, smul_eq_mul, map_mul, TensorProduct.smul_tmul', smul_eq_mul]
    | add z z' hz hz' =>
      rw [smul_add, map_add, ZInQ.Contrib.OneProof.Ms7Mx.E4.famMk_add, hz, hz', map_add,
        ZInQ.Contrib.OneProof.Ms7Mx.E4.famMk_add, smul_add]
  left_inv z := by
    change (stageTensorEquivZ P hFull s).symm
      ((ZInQ.Manuscript.RC.CoefModules.CoefMod.equiv (Acoef s) (P.alphaF s s) _).symm
        ((ZInQ.Manuscript.RC.CoefModules.CoefMod.equiv (Acoef s) (P.alphaF s s) _)
          (stageTensorEquivZ P hFull s z))) = z
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv m := by
    change (ZInQ.Manuscript.RC.CoefModules.CoefMod.equiv (Acoef s) (P.alphaF s s) _)
      (stageTensorEquivZ P hFull s ((stageTensorEquivZ P hFull s).symm
        ((ZInQ.Manuscript.RC.CoefModules.CoefMod.equiv (Acoef s) (P.alphaF s s) _).symm
          (show ZInQ.Manuscript.RC.CoefModules.CoefMod (Acoef s) (P.alphaF s s)
            (TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)) from m)))) = m
    rw [LinearEquiv.apply_symm_apply]
    exact LinearEquiv.apply_symm_apply _ _

/-- The same equivalence after restriction to a decomposition group. Definition. -/
def stageTensorEquivLoc (v : HeightOneSpectrum (𝓞 C.K)) :
    StageRing s ⊗[ℤ] ResMod (locMap C.K S v) (Lev C.K S ((Ecurve ℓ).baseChange C.K) s) ≃ₗ[
      StageRing s] ResMod (locMap C.K (P.S s) v) (famM P s s) :=
  stageTensorEquiv P hFull s

/-- **The stage coefficient map is `y ↦ 1 ⊗ (y mod 2^s)`** through `stageTensorEquivLoc`.
PROVED. -/
theorem stageCoefLoc_eq_tensor (v : HeightOneSpectrum (𝓞 C.K))
    (t : ResMod (locMap C.K S v) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) :
    stageCoefLoc P hFull s v t = stageTensorEquivLoc P hFull s v
      ((1 : StageRing s) ⊗ₜ[ℤ]
        ZInQ.Contrib.RC53Assist.Finiteness.projLevRes (locMap C.K S v) s t) := by
  have h1 : stageTensorEquivLoc P hFull s v ((1 : StageRing s) ⊗ₜ[ℤ]
      ZInQ.Contrib.RC53Assist.Finiteness.projLevRes (locMap C.K S v) s t) =
      famMk P s ((ZInQ.Manuscript.RC.Limits.stageEquiv s 1) ⊗ₜ[ℤ] stageTors P hFull s
        (ZInQ.Contrib.RC53Assist.Finiteness.projLevRes (locMap C.K S v) s t)) :=
    rfl
  rw [h1, map_one]
  rfl

omit [(Ecurve ℓ).IsElliptic] in
/-- **`2^s = 0` in `A_s`.** PROVED. -/
theorem two_pow_stage (s : ℕ) : (2 : StageRing s) ^ s = 0 := by
  apply (ZInQ.Manuscript.RC.Limits.stageEquiv s).injective
  rw [map_pow, map_ofNat, map_zero]
  have h2 : (2 : ZMod (2 ^ s)) ^ s = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ s)
  have h3 : (2 : ZInQ.Manuscript.RC.Limits.StageA s) ^ s =
      algebraMap (ZMod (2 ^ s)) (ZInQ.Manuscript.RC.Limits.StageA s) ((2 : ZMod (2 ^ s)) ^ s) := by
    rw [map_pow, map_ofNat]
  rw [h3, h2, map_zero]

omit [(Ecurve ℓ).IsElliptic] in
/-- `2^s` maps to zero in `A_s`. PROVED. -/
theorem algebraMap_two_pow_stage (s : ℕ) :
    algebraMap ℤ_[2] (StageRing s) ((2 : ℤ_[2]) ^ s) = 0 := by
  rw [map_pow, map_ofNat]
  exact two_pow_stage s

/-- **The coefficient reduction of the local cochains above `2N` is an isomorphism** in every
degree: at `v ∈ P_K` and `h_x = 1`, the `A_s`-linear extension of `c ∘ -` on continuous local
cochains `C^•(G_v, T₂E) → C^•(G_v, M_s)`. PROVED. -/
theorem fullLocalStageReduction_bijective (hh : Fam.h x = 1) (hSs : S ⊆ P.S s)
    {v : HeightOneSpectrum (𝓞 C.K)} (hv : v ∈ P.Pk) (m : ℤ) :
    Function.Bijective
      ((ZInQ.Contrib.RC53Assist.CalibrationIntegral.continuousCoefficientComplexMap
        (stageCoefLoc P hFull s v) (continuous_stageCoefLoc P hFull s v)
        (fun g t => (stageCoefLoc_smul_Pk P hFull s hh hSs hv g t).symm)).extend.f m).hom := by
  have : HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K) := ⟨hFull⟩
  exact ZInQ.Contrib.RC53Assist.CalibrationShape.continuousReduction_bijective
    (ZInQ.Contrib.RC53Assist.Finiteness.isTwoAdicLimit_tateRes C.K S
      ((Ecurve ℓ).baseChange C.K) (locMap C.K S v)) s
    (stageCoefLoc P hFull s v) (continuous_stageCoefLoc P hFull s v)
    (fun g t => (stageCoefLoc_smul_Pk P hFull s hh hSs hv g t).symm)
    (stageTensorEquivLoc P hFull s v) (stageCoefLoc_eq_tensor P hFull s v)
    (algebraMap_two_pow_stage s) m

end ZInQ.Contrib.OneProof.Ms3StageInverse
