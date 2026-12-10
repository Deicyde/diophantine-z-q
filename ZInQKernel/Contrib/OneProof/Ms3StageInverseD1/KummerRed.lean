import ZInQKernel.Contrib.OneProof.Ms3StageInverseD1.SelReduction
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.FiniteSetting

/-!
# The 2-adic Kummer Selmer complex modulo `2^s` (D1.b)

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5324) and the support change at the moving
prime (tex 3483–3496): the source of the support change is the Selmer complex of
`T/2^s = E(K_S)[2^s]` over `ℤ₂/2^s`, with the 2-adic Kummer conditions reduced modulo `2^s`.

* `LevMod K S W s` (abbreviation): main's `CoefMod (ℤ₂/2^s) 1 (E(K_S)[2^s])`, i.e.
  `ℤ₂/2^s ⊗_ℤ E(K_S)[2^s]` with the Galois action on the second factor (finite, discrete,
  continuous action: main's instances);
* `algebraMap_eq_resN` (PROVED): `a ↦ (a mod 2^s)` in `ℤ₂/2^s`;
* `kummerRed s` (definition): `T₂E → LevMod`, `t ↦ 1 ⊗ (t mod 2^s)`, semilinear along
  `ℤ₂ → ℤ₂/2^s`; continuous and Galois-equivariant (PROVED);
* **`kummerCondsMod hFull s`** (definition): the 2-adic Kummer conditions modulo `2^s`,
  `U_v = ℤ₂/2^s ⊗ U_v^{Kum}`, as `GaloisLocalConditions K S (ℤ₂/2^s) (LevMod K S W s)`;
* **`tateKummerReductionGHom hFull s`** (definition): the chain map
  `ℤ₂/2^s ⊗ C_f(G_{K,S}, T₂E; Kum) → C_f(G_{K,S}, T/2^s; kummerCondsMod)`;
* **`tateKummerReductionGHom_bijective`** (PROVED): bijective in every degree, for finite `S`.

Kinds: definitions and PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverseD1

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx Rz)
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules (CoefMod FullTorsion)
open ZInQ.Manuscript.RC.LambdaCoef (TateS Lev projLev levTop continuousSMul_lev
  HasFullTwoTorsion resN continuous_projLev)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData tateKummerLocalConditions)
open ZInQ.Contrib.RC53Assist.Finiteness (projLevRes isTwoAdicLimit_tateRes isTwoAdicLimit_tate)

attribute [local instance] levTop continuousSMul_lev

/-- **`T/2^s` over `ℤ₂/2^s`**: main's `CoefMod (ℤ₂/2^s) 1 (E(K_S)[2^s])`. Abbreviation. -/
abbrev LevMod (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
    (W : WeierstrassCurve K) (s : ℕ) : Type :=
  CoefMod (Rz s) (1 : GKS K S →* (Rz s)ˣ) (Lev K S W s)

/-- **`a ↦ (a mod 2^s)` in `ℤ₂/2^s`.** PROVED. -/
theorem algebraMap_eq_resN (s : ℕ) (a : ℤ_[2]) :
    algebraMap ℤ_[2] (Rz s) a = (resN s a : Rz s) := by
  apply (ZInQ.Contrib.OneProof.Ms3StageInverse.rzEquivZMod s).injective
  rw [map_natCast, resN, ZMod.natCast_zmod_val]
  rfl

/-- `2^s = 0` in `ℤ₂/2^s`. PROVED. -/
theorem algebraMap_two_pow_rz (s : ℕ) : algebraMap ℤ_[2] (Rz s) ((2 : ℤ_[2]) ^ s) = 0 := by
  change Ideal.Quotient.mk (ZInQ.Manuscript.RC.BaseZeroLimit.twoAdicStage s) ((2 : ℤ_[2]) ^ s) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K}

/-- **The reduction `T₂E → T/2^s`, `t ↦ 1 ⊗ (t mod 2^s)`**, semilinear along `ℤ₂ → ℤ₂/2^s`.
Definition (semilinearity PROVED). -/
def kummerRed (s : ℕ) : TateS K S W →ₛₗ[algebraMap ℤ_[2] (Rz s)] LevMod K S W s where
  toFun t := CoefMod.equiv (Rz s) 1 (Lev K S W s) ((1 : Rz s) ⊗ₜ[ℤ] projLev s t)
  map_add' t t' := by rw [map_add, TensorProduct.tmul_add, map_add]
  map_smul' a t := by
    change (1 : Rz s) ⊗ₜ[ℤ] (resN s a • projLev s t) =
      algebraMap ℤ_[2] (Rz s) a • ((1 : Rz s) ⊗ₜ[ℤ] projLev s t)
    rw [algebraMap_eq_resN, Nat.cast_smul_eq_nsmul]
    exact map_nsmul (TensorProduct.mk ℤ (Rz s) (Lev K S W s) 1) _ _

theorem kummerRed_apply (s : ℕ) (t : TateS K S W) :
    kummerRed s t = CoefMod.equiv (Rz s) 1 (Lev K S W s) ((1 : Rz s) ⊗ₜ[ℤ] projLev s t) :=
  rfl

/-- The reduction is continuous. PROVED. -/
theorem continuous_kummerRed (s : ℕ) : Continuous (kummerRed (K := K) (S := S) (W := W) s) :=
  (continuous_of_discreteTopology (f := fun x : Lev K S W s =>
    CoefMod.equiv (Rz s) (1 : GKS K S →* (Rz s)ˣ) (Lev K S W s) ((1 : Rz s) ⊗ₜ[ℤ] x))).comp
    (continuous_projLev s)

/-- The reduction is `G_{K,S}`-equivariant. PROVED. -/
theorem kummerRed_galois (s : ℕ) (σ : GKS K S) (t : TateS K S W) :
    kummerRed s (σ • t) = σ • kummerRed s t := by
  rw [kummerRed_apply, kummerRed_apply, CoefMod.smul_tmul, MonoidHom.one_apply, Units.val_one,
    one_mul]
  rfl

variable [W.IsElliptic]

variable (W) in
/-- **The 2-adic Kummer conditions modulo `2^s`**: `U_v = ℤ₂/2^s ⊗ U_v^{Kum}`, with `i_v` the
reduction of local cochains after `ℤ₂/2^s ⊗ i_v^{Kum}`. Definition. -/
def kummerCondsMod (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (s : ℕ) :
    GaloisLocalConditions K S (Rz s) (LevMod K S W s) :=
  bcConditions (Rz s) (kummerRed s) (continuous_kummerRed s) (kummerRed_galois s)
    (tateKummerLocalConditions S W hFull)

variable (W) in
/-- **D1.b, the reduction chain map**
`ℤ₂/2^s ⊗ C_f(G_{K,S}, T₂E; Kum) → C_f(G_{K,S}, T/2^s; kummerCondsMod)`. Definition. -/
def tateKummerReductionGHom (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (s : ℕ) :
    GHom (bcCx (Rz s) (selCx (tateKummerSelData S W hFull)))
      (selCx (galoisSelData K S (Rz s) (LevMod K S W s) (kummerCondsMod W hFull s))) :=
  selRedGHom (Rz s) (kummerRed s) (continuous_kummerRed s) (kummerRed_galois s)
    (tateKummerLocalConditions S W hFull)

variable (W) in
/-- **D1.b: the reduction chain map is bijective in every degree** (finite `S`). PROVED. -/
theorem tateKummerReductionGHom_bijective
    (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (hS : S.Finite) (s : ℕ) (n : ℤ) :
    Function.Bijective ((tateKummerReductionGHom W hFull s).f n n rfl) := by
  classical
  have : HasFullTwoTorsion K S W := ⟨hFull⟩
  have : Fintype (Places K S) := hS.fintype
  exact selRedGHom_bijective (Rz s) (kummerRed s) (continuous_kummerRed s) (kummerRed_galois s)
    (tateKummerLocalConditions S W hFull) n
    (coefGHom_globalRed_bijective (Rz s) (kummerRed s) (continuous_kummerRed s)
      (kummerRed_galois s) (isTwoAdicLimit_tate K S W) s
      (CoefMod.equiv (Rz s) (1 : GKS K S →* (Rz s)ˣ) (Lev K S W s)) (fun _ => rfl)
      (algebraMap_two_pow_rz s) n)
    (fun v => coefGHom_localRed_bijective (Rz s) (kummerRed s) (continuous_kummerRed s)
      (kummerRed_galois s) v (isTwoAdicLimit_tateRes K S W (locMap K S v.1)) s
      (CoefMod.equiv (Rz s) (1 : GKS K S →* (Rz s)ˣ) (Lev K S W s)) (fun _ => rfl)
      (algebraMap_two_pow_rz s) (n - 1))

end ZInQ.Contrib.OneProof.Ms3StageInverseD1
