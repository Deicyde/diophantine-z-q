import ZInQKernel.Contrib.CloudB3RC53.GenuineInst.NatHomology
import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.TauCetiComparison
import ZInQKernel.Contrib.RC53Assist.Calibration.GenuineLocalBlocks

/-!
# R1: the local cohomology `locH` is continuous cohomology (lane C)

The local cohomology of the calibration, `locH W i α v n = Hⁿ(K_v, M_i)`, is the homology of the
extension by zero (`natCx`) of the continuous cochains of `G_{K_v}` with values in `M_i`, acting
through `locMap`. This file identifies it, as an `A_i`-module, with the continuous cohomology
`contCohomology` of the `ℕ`-indexed complex in every degree, and in degrees one and two, as an
additive group compatible with the `A_i`-action, with Tau Ceti's explicit continuous cohomology
`Z¹/B¹`, `Z²/B²` (Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, Ch. I §2).

* `natHomologySuccIso`, `natHomologyIso` (definitions): `Hⁿ` of the extension by zero of an
  `ℕ`-indexed complex is `Hⁿ` of the complex, for every `n` (degree `0`: main's `natH0Iso`).
* **`locHIso`** (definition): `locH W i α v n ≅ contCohomology A_i G_{K_v} M_i n`, `A_i`-linear.
* `contCochainsMap_smul_id`, `contCohomologyMap_smul_id` (PROVED): the coefficient map `a • id`
  induces multiplication by `a` on continuous cohomology.
* **`locH1AddEquiv`**, **`locH2AddEquiv`** (definitions): `H¹`, `H²` of `locH` are Tau Ceti's explicit
  `H1`, `H2` of `G_{K_v}` with coefficients `M_i`; **`locH1AddEquiv_smul`**, **`locH2AddEquiv_smul`**
  (PROVED): multiplication by `a ∈ A_i` corresponds to the coefficient map `a • ·`
  (`explicitCoeff1`, `explicitCoeff2`).
* **`explicitH1AbsEquiv`**, **`explicitH2AbsEquiv`** (definitions): transport of explicit `H1`, `H2`
  from `Field.absoluteGaloisGroup F` to Tau Ceti's `AbsoluteGaloisGroup F` along
  `TauCeti.absoluteGaloisGroupRestrictEquiv` and an equivariant additive equivalence of discrete
  coefficients (Tau Ceti's `explicitMap1Equiv`, `explicitMap2Equiv`).

Kinds: definitions and PROVED theorems. No arithmetic input.
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open TauCeti.ContCohomology

/-! ### Homology of the extension by zero in every degree -/

section NatHomology

variable {k : Type} [CommRing k] (K : CochainComplex (ModuleCat.{0} k) ℕ)

/-- The short complexes of `(natCx K).toCC` and of `K` at `n, n+1, n+2` agree. -/
def natScSuccIso (n : ℕ) :
    (natCx K).toCC.sc' (n : ℤ) ((n + 1 : ℕ) : ℤ) ((n + 2 : ℕ) : ℤ) ≅ K.sc' n (n + 1) (n + 2) :=
  ShortComplex.isoMk (Iso.refl (K.X n)) (Iso.refl (K.X (n + 1))) (Iso.refl (K.X (n + 2)))
    (by
      ext x
      change (K.d n (n + 1)).hom x = ((natCx K).toCC.d (n : ℤ) ((n + 1 : ℕ) : ℤ)).hom x
      rw [GCx.toCC_d_hom (natCx K) (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega) x]
      rfl)
    (by
      ext x
      change (K.d (n + 1) (n + 2)).hom x =
        ((natCx K).toCC.d ((n + 1 : ℕ) : ℤ) ((n + 2 : ℕ) : ℤ)).hom x
      rw [GCx.toCC_d_hom (natCx K) ((n + 1 : ℕ) : ℤ) ((n + 2 : ℕ) : ℤ) (by omega) x]
      rfl)

/-- **`Hⁿ⁺¹` of the extension by zero is `Hⁿ⁺¹` of the `ℕ`-indexed complex.** -/
def natHomologySuccIso (n : ℕ) :
    (natCx K).toCC.homology ((n + 1 : ℕ) : ℤ) ≅ K.homology (n + 1) :=
  (natCx K).toCC.homologyIsoSc' (n : ℤ) ((n + 1 : ℕ) : ℤ) ((n + 2 : ℕ) : ℤ)
      (by simp) (by simp; omega) ≪≫
    ShortComplex.homologyMapIso (natScSuccIso K n) ≪≫
    (K.homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp)).symm

/-- **`Hⁿ` of the extension by zero is `Hⁿ` of the `ℕ`-indexed complex**, every `n`. -/
def natHomologyIso : (n : ℕ) → (natCx K).toCC.homology (n : ℤ) ≅ K.homology n
  | 0 => ZInQ.Contrib.CloudB3RC53.GenuineInst.natH0Iso K
  | n + 1 => natHomologySuccIso K n

end NatHomology

/-! ### `locH` is continuous cohomology -/

section LocH

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) (i : ℕ) (α : GKS K S →* (Acoef i)ˣ) [IsOpenKer α]
  (v : Places K S)

/-- The local coefficient module `M_i|_{G_{K_v}}`: `M_i` with `G_{K_v}` acting through `locMap`. -/
abbrev LocMod : Type := ResMod (locMap K S v.1) (Mcoef K S W i α)

/-- **R1: `locH W i α v n = Hⁿ_cont(G_{K_v}, M_i)`**, as `A_i`-modules, every `n`. -/
def locHIso (n : ℕ) :
    ZInQ.Contrib.RC53Assist.Calibration.locH W i α v (n : ℤ) ≅
      contCohomology (Acoef i) (Gloc K v.1) (LocMod W i α v) n :=
  natHomologyIso _ n

end LocH

/-! ### Multiplication by a scalar through the coefficients -/

section Smul

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]

omit [IsTopologicalGroup G] in
/-- The coefficient map `a • id` is continuous (discrete coefficients). -/
theorem continuous_smul_id (a : k) : Continuous ((a • LinearMap.id : M →ₗ[k] M)) :=
  continuous_of_discreteTopology

omit [IsTopologicalGroup G] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M] in
/-- The coefficient map `a • id` is equivariant. -/
theorem smul_id_equivariant (a : k) (g : G) (m : M) :
    (a • LinearMap.id : M →ₗ[k] M) ((ContinuousMonoidHom.id G) g • m) =
      g • (a • LinearMap.id : M →ₗ[k] M) m := by
  change a • (g • m) = g • (a • m)
  exact (smul_comm g a m).symm

/-- **The cochain map of `a • id` is `a` times the identity.** PROVED. -/
theorem contCochainsMap_smul_id (a : k) :
    contCochainsMap (ContinuousMonoidHom.id G) (a • LinearMap.id : M →ₗ[k] M)
        (continuous_smul_id a) (smul_id_equivariant a) = a • 𝟙 (contCochains k G M) := by
  ext n x
  refine contCochains_ext fun v => ?_
  rfl

/-- **`a • id` on the coefficients is multiplication by `a` on continuous cohomology.** PROVED. -/
theorem contCohomologyMap_smul_id (a : k) (n : ℕ) (x : contCohomology k G M n) :
    (contCohomologyMap (ContinuousMonoidHom.id G) (a • LinearMap.id : M →ₗ[k] M)
        (continuous_smul_id a) (smul_id_equivariant a) n).hom x = a • x := by
  rw [contCohomologyMap, contCochainsMap_smul_id, HomologicalComplex.homologyMap_smul,
    HomologicalComplex.homologyMap_id]
  rfl

/-- The scalar `a` as an equivariant additive map of coefficients. -/
def smulHom (a : k) : M →+[G] M where
  toFun m := a • m
  map_smul' g m := (smul_comm g a m).symm
  map_zero' := smul_zero a
  map_add' := smul_add a

/-- **Degree one: multiplication by `a` is the coefficient map `a • ·` on explicit `H¹`.** -/
theorem contH1AddEquiv_smul (a : k) (x : contCohomology k G M 1) :
    contH1AddEquiv k G M (a • x) =
      explicitCoeff1 G M (smulHom a) continuous_of_discreteTopology (contH1AddEquiv k G M x) := by
  rw [← contCohomologyMap_smul_id a 1 x, contH1AddEquiv_naturality, explicitCoeff1_eq_explicitMap1]
  rfl

/-- **Degree two: multiplication by `a` is the coefficient map `a • ·` on explicit `H²`.** -/
theorem contH2AddEquiv_smul (a : k) (x : contCohomology k G M 2) :
    contH2AddEquiv k G M (a • x) =
      explicitCoeff2 G M (smulHom a) continuous_of_discreteTopology (contH2AddEquiv k G M x) := by
  rw [← contCohomologyMap_smul_id a 2 x, contH2AddEquiv_naturality, explicitCoeff2_eq_explicitMap2]
  rfl

end Smul

/-! ### `locH` in degrees one and two, explicitly -/

section LocExplicit

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) (i : ℕ) (α : GKS K S →* (Acoef i)ˣ) [IsOpenKer α]
  (v : Places K S)

/-- **R1, degree one**: `H¹(K_v, M_i)` is Tau Ceti's explicit `Z¹/B¹` of `G_{K_v}` with
coefficients `M_i`. -/
def locH1AddEquiv :
    ZInQ.Contrib.RC53Assist.Calibration.locH W i α v 1 ≃+ H1 (Gloc K v.1) (LocMod W i α v) :=
  (locHIso W i α v 1).toLinearEquiv.toAddEquiv.trans
    (contH1AddEquiv (Acoef i) (Gloc K v.1) (LocMod W i α v))

/-- **R1, degree two**: `H²(K_v, M_i)` is Tau Ceti's explicit `Z²/B²`. -/
def locH2AddEquiv :
    ZInQ.Contrib.RC53Assist.Calibration.locH W i α v 2 ≃+ H2 (Gloc K v.1) (LocMod W i α v) :=
  (locHIso W i α v 2).toLinearEquiv.toAddEquiv.trans
    (contH2AddEquiv (Acoef i) (Gloc K v.1) (LocMod W i α v))

/-- **`A_i`-compatibility in degree one**: multiplication by `a` on `H¹(K_v, M_i)` is the
coefficient map `a • ·` on explicit `H¹`. PROVED. -/
theorem locH1AddEquiv_smul (a : Acoef i)
    (x : ZInQ.Contrib.RC53Assist.Calibration.locH W i α v 1) :
    locH1AddEquiv W i α v (a • x) =
      explicitCoeff1 (Gloc K v.1) (LocMod W i α v) (smulHom a) continuous_of_discreteTopology
        (locH1AddEquiv W i α v x) := by
  change contH1AddEquiv (Acoef i) (Gloc K v.1) (LocMod W i α v)
    ((locHIso W i α v 1).toLinearEquiv (a • x)) = _
  rw [LinearEquiv.map_smul]
  exact contH1AddEquiv_smul (G := Gloc K v.1) (M := LocMod W i α v) a _

/-- **`A_i`-compatibility in degree two.** PROVED. -/
theorem locH2AddEquiv_smul (a : Acoef i)
    (x : ZInQ.Contrib.RC53Assist.Calibration.locH W i α v 2) :
    locH2AddEquiv W i α v (a • x) =
      explicitCoeff2 (Gloc K v.1) (LocMod W i α v) (smulHom a) continuous_of_discreteTopology
        (locH2AddEquiv W i α v x) := by
  change contH2AddEquiv (Acoef i) (Gloc K v.1) (LocMod W i α v)
    ((locHIso W i α v 2).toLinearEquiv (a • x)) = _
  rw [LinearEquiv.map_smul]
  exact contH2AddEquiv_smul (G := Gloc K v.1) (M := LocMod W i α v) a _

end LocExplicit

/-! ### Transport to Tau Ceti's absolute Galois group -/

section Abs

variable {F : Type} [Field F]
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (Field.absoluteGaloisGroup F) M] [ContinuousSMul (Field.absoluteGaloisGroup F) M]
  {N : Type} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction (TauCeti.AbsoluteGaloisGroup F) N]
  [ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) N]

omit [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (Field.absoluteGaloisGroup F) M]
  [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) N] in
/-- The compatibility of `e` with `TauCeti.absoluteGaloisGroupRestrictEquiv`, read along its
inverse. -/
theorem abs_equivariant (e : M ≃+ N)
    (he : ∀ (σ : Field.absoluteGaloisGroup F) (m : M),
      e (σ • m) = TauCeti.absoluteGaloisGroupRestrictEquiv F σ • e m)
    (τ : TauCeti.AbsoluteGaloisGroup F) (m : M) :
    e ((TauCeti.absoluteGaloisGroupRestrictEquiv F).symm τ • m) = τ • e m := by
  rw [he, ContinuousMulEquiv.apply_symm_apply]

/-- **Explicit `H¹` over `Field.absoluteGaloisGroup F` is explicit `H¹` over Tau Ceti's
`AbsoluteGaloisGroup F`**, along an equivariant additive equivalence of discrete coefficients. -/
def explicitH1AbsEquiv (e : M ≃+ N)
    (he : ∀ (σ : Field.absoluteGaloisGroup F) (m : M),
      e (σ • m) = TauCeti.absoluteGaloisGroupRestrictEquiv F σ • e m) :
    H1 (Field.absoluteGaloisGroup F) M ≃+ H1 (TauCeti.AbsoluteGaloisGroup F) N :=
  explicitMap1Equiv _ M _ N (TauCeti.absoluteGaloisGroupRestrictEquiv F).symm e
    continuous_of_discreteTopology continuous_of_discreteTopology (abs_equivariant e he)

/-- **Explicit `H²` over `Field.absoluteGaloisGroup F` is explicit `H²` over Tau Ceti's
`AbsoluteGaloisGroup F`.** -/
def explicitH2AbsEquiv (e : M ≃+ N)
    (he : ∀ (σ : Field.absoluteGaloisGroup F) (m : M),
      e (σ • m) = TauCeti.absoluteGaloisGroupRestrictEquiv F σ • e m) :
    H2 (Field.absoluteGaloisGroup F) M ≃+ H2 (TauCeti.AbsoluteGaloisGroup F) N :=
  explicitMap2Equiv _ M _ N (TauCeti.absoluteGaloisGroupRestrictEquiv F).symm e
    continuous_of_discreteTopology continuous_of_discreteTopology (abs_equivariant e he)

end Abs

end ZInQ.Contrib.LocalCoh
