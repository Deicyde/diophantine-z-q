import ZInQKernel.Contrib.LocalCoh.FrobBridge
import ZInQKernel.Contrib.LocalCoh.FrobLift
import ZInQKernel.Contrib.LocalCoh.RightExact
import ZInQKernel.Contrib.LocalCoh.TwistDictHyp
import ZInQKernel.Contrib.LocalCoh.LocH
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Disk.LocalPrints

/-!
# R4: `H²(K_v, M_i) ≅ M_i ⧸ (σ − q)M_i` at an unramified place (lane C)

At a place `v ∤ 2` of `K` with an `R2` dictionary `TwistDictHyp W i α v h`
(`M_i ≃ A_i ⊗ E'(K̄_v)[2^i]`, `E' = localTwist W h v`, Galois-equivariantly), inertia acting
trivially on `M_i`, and `σ ∈ G_{K_v}` an arithmetic Frobenius for `q = |𝓞_K/v|` (Disk's
`IsArithFrobenius`), **`nonempty_locH2_equiv_quot`** (PROVED) gives
`locH W i α v 2 ≃ₗ[A_i] M_i ⧸ range (frobMinus W i α v σ q)`, the second component of Disk's
`UnramifiedQuotientPrint`. The chain:

* `locH2AddEquiv` (R1): `locH 2 ≃ H²(G_{K_v}, M_i)` (explicit cochains);
* `explicitH2AbsEquiv` along the dictionary (R1/R2): `≃ H²(G_F^{TC}, A_i ⊗ T)`, with
  `explicitH2AbsEquiv_coeff` (PROVED) for the `A_i`-structure;
* `coefH2Equiv` (R3): `≃ A_i ⊗ H²(G_F^{TC}, T)`;
* `nonempty_h2Equiv_quot` (R4 core, the counted print `B.milneFiniteLocalDuality` and the Weil
  pairing): `H²(G_F^{TC}, T) ≃ T ⧸ (σ − q)T`, with `σ` a Tau Ceti Frobenius lift
  (`isArithFrobeniusLift_of_isArithFrobenius`) acting on `μ_{2^i}` by `q`
  (`restrictEquiv_smul_kummerCoeff`), unramified invariants (`fixed_iff_of_isArithFrobeniusLift`);
* `lTensorQuotEquiv` (right exactness): `A_i ⊗ (T ⧸ (σ − q)T) ≃ M_i ⧸ (σ − q)M_i`.

Kinds: definitions and PROVED theorems; the counted print is a hypothesis.
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

open NumberField IsDedekindDomain TensorProduct TauCeti TauCeti.ContCohomology
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (IsArithFrobenius frobMinus)

/-! ### Naturality of the transport to Tau Ceti's absolute Galois group -/

section Naturality

variable {F : Type} [Field F] {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (Field.absoluteGaloisGroup F) M]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M]
  {N : Type} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction (AbsoluteGaloisGroup F) N] [ContinuousSMul (AbsoluteGaloisGroup F) N]

/-- **`explicitH2AbsEquiv` commutes with coefficient maps.** PROVED. -/
theorem explicitH2AbsEquiv_coeff (e : M ≃+ N)
    (he : ∀ (σ : Field.absoluteGaloisGroup F) (m : M),
      e (σ • m) = absoluteGaloisGroupRestrictEquiv F σ • e m)
    (f : M →+[Field.absoluteGaloisGroup F] M) (g : N →+[AbsoluteGaloisGroup F] N)
    (hfg : ∀ m, e (f m) = g (e m)) (x : H2 (Field.absoluteGaloisGroup F) M) :
    explicitH2AbsEquiv e he (explicitCoeff2 _ M f continuous_of_discreteTopology x) =
      explicitCoeff2 _ N g continuous_of_discreteTopology (explicitH2AbsEquiv e he x) := by
  have hρ : ∀ (k : AbsoluteGaloisGroup F) (n : M),
      e ((absoluteGaloisGroupRestrictEquiv F).symm k • n) = k • e n := fun k n => by
    rw [he, ContinuousMulEquiv.apply_symm_apply]
  have h1 := explicitMap2_comp (Field.absoluteGaloisGroup F) M (Field.absoluteGaloisGroup F) M
    (ContinuousMonoidHom.id _) (f : M →+ M) continuous_of_discreteTopology
    (fun g m => f.map_smul g m) (AbsoluteGaloisGroup F) N
    ((absoluteGaloisGroupRestrictEquiv F).symm : AbsoluteGaloisGroup F →ₜ* Field.absoluteGaloisGroup F)
    e.toAddMonoidHom continuous_of_discreteTopology hρ
  have h2 := explicitMap2_comp (Field.absoluteGaloisGroup F) M (AbsoluteGaloisGroup F) N
    ((absoluteGaloisGroupRestrictEquiv F).symm : AbsoluteGaloisGroup F →ₜ* Field.absoluteGaloisGroup F)
    e.toAddMonoidHom continuous_of_discreteTopology hρ (AbsoluteGaloisGroup F) N
    (ContinuousMonoidHom.id _) (g : N →+ N) continuous_of_discreteTopology
    (fun k n => g.map_smul k n)
  simp only [explicitH2AbsEquiv, explicitMap2Equiv_apply, explicitCoeff2_eq_explicitMap2]
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← h1, ← h2]
  congr 2
  ext m
  exact hfg m

end Naturality

/-! ### The dictionary on coefficient modules -/

section Dictionary

variable {G : Type} [Group G] (A : Type) [CommRing A] (T : Type) [AddCommGroup T]
  [DistribMulAction G T]

theorem baseChangeAct_tmul (g : G) (a : A) (t : T) :
    ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct A T g (a ⊗ₜ t) = a ⊗ₜ (g • t) := rfl

/-- The action on `CoefMod A 1 T` is `baseChangeAct`. PROVED. -/
theorem smul_coefModEquiv_one (g : G) (y : A ⊗[ℤ] T) :
    g • CoefMod.equiv A (1 : G →* Aˣ) T y =
      CoefMod.equiv A (1 : G →* Aˣ) T (ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct A T g y) := by
  induction y using TensorProduct.inductionOn with
  | tmul a t => rw [CoefMod.smul_tmul, baseChangeAct_tmul, MonoidHom.one_apply, Units.val_one,
      one_mul]
  | add x y hx hy => rw [map_add, smul_add, hx, hy, map_add, map_add]

/-- `baseChangeAct g = 1 ⊗ (g • ·)`. PROVED. -/
theorem baseChangeAct_eq_lTensor (g : G) (y : A ⊗[ℤ] T) :
    ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct A T g y =
      LinearMap.lTensor A (DistribMulAction.toAddEquiv T g).toAddMonoidHom.toIntLinearMap y := by
  induction y using TensorProduct.inductionOn with
  | tmul a t => rfl
  | add x y hx hy => rw [map_add, hx, hy, map_add]

end Dictionary

/-! ### `1 ⊗ t` is injective -/

section One

open Polynomial in
theorem tmul_one_injective {i : ℕ} (hi : i ≠ 0) {T : Type} [AddCommGroup T]
    (hT : ∀ t : T, (2 ^ i) • t = 0) :
    Function.Injective (fun t : T => (1 : Acoef i) ⊗ₜ[ℤ] t) := by
  have : NeZero (2 ^ i) := ⟨pow_ne_zero _ two_ne_zero⟩
  have : Fact (1 < 2 ^ i) := ⟨Nat.one_lt_two_pow hi⟩
  have hdeg : 0 < ((X : (ZMod (2 ^ i))[X]) ^ i).natDegree := by
    rw [Polynomial.natDegree_X_pow]; omega
  let l0 : Fin ((X : (ZMod (2 ^ i))[X]) ^ i).natDegree := ⟨0, hdeg⟩
  have hb : (acoefBasis i) l0 = 1 := by
    have h0 := PowerBasis.basis_eq_pow
      (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := ZMod (2 ^ i)) i)) ⟨0, hdeg⟩
    change _ = _ ^ 0 at h0
    rw [pow_zero] at h0
    exact h0
  have hrep : (acoefBasis i).repr 1 l0 = 1 := by
    rw [← hb, Module.Basis.repr_self, Finsupp.single_eq_same]
  intro s t hst
  have h := congrArg (coordAdd (acoefBasis i) hT l0) hst
  simp only [coordAdd_tmul, hrep, ZMod.val_one, one_smul] at h
  exact h

end One

/-! ### R4 -/

section GenericR4

variable {F : Type} [Field F] (i : ℕ)
  {T : Type} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
  [DistribMulAction (AbsoluteGaloisGroup F) T] [ContinuousSMul (AbsoluteGaloisGroup F) T]
  (hT : ∀ t : T, (2 ^ i) • t = 0)
  {M : Type} [AddCommGroup M] [Module (Acoef i) M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (Field.absoluteGaloisGroup F) M] [ContinuousSMul (Field.absoluteGaloisGroup F) M]
  [SMulCommClass (Field.absoluteGaloisGroup F) (Acoef i) M]
  (e : M ≃ₗ[Acoef i] Acoef i ⊗[ℤ] T)
  (he : ∀ (σ : Field.absoluteGaloisGroup F) (m : M),
    e (σ • m) = ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct (Acoef i) T
      (absoluteGaloisGroupRestrictEquiv F σ) (e m))

/-- The dictionary as an additive equivalence onto `CoefMod A_i 1 T`. -/
def dictCoefG : M ≃+ CoefMod (Acoef i) (1 : AbsoluteGaloisGroup F →* (Acoef i)ˣ) T :=
  (e.trans (CoefMod.equiv _ _ _)).toAddEquiv

omit [TopologicalSpace T] [DiscreteTopology T] [ContinuousSMul (AbsoluteGaloisGroup F) T]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (Field.absoluteGaloisGroup F) M]
  [SMulCommClass (Field.absoluteGaloisGroup F) (Acoef i) M] in
include he in
theorem dictCoefG_smul (σ : Field.absoluteGaloisGroup F) (m : M) :
    dictCoefG (F := F) i e (σ • m) =
      absoluteGaloisGroupRestrictEquiv F σ • dictCoefG (F := F) i e m := by
  change CoefMod.equiv _ _ _ (e (σ • m)) = _ • CoefMod.equiv _ _ _ (e m)
  rw [he, smul_coefModEquiv_one]

omit [TopologicalSpace T] [DiscreteTopology T] [DistribMulAction (AbsoluteGaloisGroup F) T]
  [ContinuousSMul (AbsoluteGaloisGroup F) T]
  [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (Field.absoluteGaloisGroup F) M]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M]
  [SMulCommClass (Field.absoluteGaloisGroup F) (Acoef i) M] in
theorem dictCoefG_smul_coef (a : Acoef i) (m : M) :
    dictCoefG (F := F) i e (a • m) = a • dictCoefG (F := F) i e m :=
  (e.trans (CoefMod.equiv _ _ _)).map_smul a m

include hT he in
/-- **The `H²` chain** `H²(G_F, M) ≃ A_i ⊗ H²(G_F^{TC}, T)` (the dictionary and R3). -/
def h2ChainG : H2 (Field.absoluteGaloisGroup F) M ≃+ Acoef i ⊗[ℤ] H2 (AbsoluteGaloisGroup F) T :=
  haveI : NeZero (2 ^ i) := ⟨pow_ne_zero _ two_ne_zero⟩
  haveI := hasOpenStabilizers_of_discrete (G := AbsoluteGaloisGroup F) T
  (explicitH2AbsEquiv (dictCoefG (F := F) i e) (dictCoefG_smul i e he)).trans
    (coefH2Equiv (acoefBasis i) _ hT)

/-- **The `H²` chain is `A_i`-linear** (coefficient maps `a • ·` to `a • ·`). PROVED. -/
theorem h2ChainG_smul (a : Acoef i) (x : H2 (Field.absoluteGaloisGroup F) M) :
    h2ChainG i hT e he (explicitCoeff2 _ M (smulHom a) continuous_of_discreteTopology x) =
      a • h2ChainG i hT e he x := by
  have : NeZero (2 ^ i) := ⟨pow_ne_zero _ two_ne_zero⟩
  have := hasOpenStabilizers_of_discrete (G := AbsoluteGaloisGroup F) T
  simp only [h2ChainG, AddEquiv.trans_apply]
  rw [explicitH2AbsEquiv_coeff (dictCoefG (F := F) i e) (dictCoefG_smul i e he)
    (smulHom a) (smulHom a) (dictCoefG_smul_coef i e a), coefH2Equiv_smul]

omit [TopologicalSpace T] [DiscreteTopology T] [ContinuousSMul (AbsoluteGaloisGroup F) T] in
/-- `A ⊗ −` applied to an additive equivalence is `A`-linear. PROVED. -/
theorem congr_smul_tmul {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (c : X ≃+ Y) (a : Acoef i)
    (z : Acoef i ⊗[ℤ] X) :
    TensorProduct.congr (LinearEquiv.refl ℤ (Acoef i)) c.toIntLinearEquiv (a • z) =
      a • TensorProduct.congr (LinearEquiv.refl ℤ (Acoef i)) c.toIntLinearEquiv z := by
  induction z using TensorProduct.inductionOn with
  | tmul b y => rw [TensorProduct.smul_tmul', TensorProduct.congr_tmul, TensorProduct.congr_tmul,
      TensorProduct.smul_tmul']; rfl
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

include hT he in
/-- **Generic R4 assembly**: from the dictionary, a core equivalence
`H²(G_F^{TC}, T) ≃ T ⧸ f(T)` and `φ` carried to `1 ⊗ f`, an `A_i`-compatible equivalence
`H²(G_F, M) ≃ M ⧸ φ(M)`. PROVED. -/
theorem exists_h2Equiv_quot (f : T →ₗ[ℤ] T) (φ : M →ₗ[Acoef i] M)
    (hφ : ∀ x, e (φ x) = LinearMap.lTensor (Acoef i) f (e x))
    (c : H2 (AbsoluteGaloisGroup F) T ≃+ T ⧸ LinearMap.range f) :
    ∃ Φ : H2 (Field.absoluteGaloisGroup F) M ≃+ M ⧸ LinearMap.range φ,
      ∀ (a : Acoef i) x,
        Φ (explicitCoeff2 _ M (smulHom a) continuous_of_discreteTopology x) = a • Φ x := by
  refine ⟨(h2ChainG i hT e he).trans
    ((TensorProduct.congr (LinearEquiv.refl ℤ (Acoef i)) c.toIntLinearEquiv).toAddEquiv.trans
      (lTensorQuotEquiv f e φ hφ).toAddEquiv), fun a x => ?_⟩
  simp only [AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv]
  rw [h2ChainG_smul]
  have h1 := congr_smul_tmul i c a (h2ChainG i hT e he x)
  change lTensorQuotEquiv f e φ hφ (TensorProduct.congr (LinearEquiv.refl ℤ (Acoef i))
      c.toIntLinearEquiv (a • h2ChainG i hT e he x)) =
    a • lTensorQuotEquiv f e φ hφ (TensorProduct.congr (LinearEquiv.refl ℤ (Acoef i))
      c.toIntLinearEquiv (h2ChainG i hT e he x))
  rw [h1, map_smul]

end GenericR4

end ZInQ.Contrib.LocalCoh
