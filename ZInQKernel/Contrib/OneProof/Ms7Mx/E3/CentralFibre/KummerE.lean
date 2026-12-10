import ZInQKernel.Contrib.OneProof.Ms3StageMaps.KummerModel
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ConeLimit

/-!
# Central fibre lane, E: the integral facts on the `C_K` side

`M_K = kummerModel hP` is si's finite free model of `C_K` (`Ms3StageMaps.KummerModel`), built from
`hP : KummerPerfect S W hFull` (taken as a hypothesis; produced at the headline by P6-a, ruling
adb57947 02:20Z). Here:

* `ccHomologyEquiv`: the homology of `GCx.toCC` at `j` is `HK` of the two differentials at `j`;
* `kummerTK`, `kummerHK`: the torsion lengths of `H¹(C_K)`, `H²(C_K)` (canonical, family-free);
* **`kummer_E`**: `M_K` has `H¹` of rank one with torsion length `kummerTK`, `H²` of rank one with
  torsion length `kummerHK`, and `H³` of length `kummerTK` — the last given (5.7b)'s length equality
  `length H³(C_K) = length tors H¹(C_K)` as the hypothesis `hdual`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open CategoryTheory Module Submodule
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.OneProof.Ms3StageMaps

section Glue

variable {R : Type} [CommRing R]

/-- `HK` only depends on the two maps. -/
def hkCongr {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] {f f' : M₁ →ₗ[R] M₂} {g g' : M₂ →ₗ[R] M₃} (hf : f = f')
    (hg : g = g') : HK f g ≃ₗ[R] HK f' g' := by
  subst hf; subst hg; exact LinearEquiv.refl R _

/-- With a zero outgoing map, `HK` is the cokernel. -/
def hkZeroEquiv {M₁ M₂ Z : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup Z] [Module R Z] (f : M₁ →ₗ[R] M₂) :
    HK f (0 : M₂ →ₗ[R] Z) ≃ₗ[R] (M₂ ⧸ LinearMap.range f) :=
  Submodule.Quotient.equiv _ _ ((LinearEquiv.ofTop _ (LinearMap.ker_zero)))
    (by
      ext x
      simp only [Submodule.mem_map_equiv, Submodule.mem_comap, LinearEquiv.ofTop_symm_apply,
        Submodule.subtype_apply])

/-- **Homology of `GCx.toCC` is `HK` of its differentials.** -/
def ccHomologyEquiv (A : GCx R) (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) :
    (A.toCC.homology j) ≃ₗ[R] HK (A.d i j hij) (A.d j k hjk) := by
  have hprev : (ComplexShape.up ℤ).prev j = i := by rw [CochainComplex.prev]; omega
  have hnext : (ComplexShape.up ℤ).next j = k := by rw [CochainComplex.next]; omega
  have hf : (ModuleCat.Hom.hom (A.toCC.sc' i j k).f) = A.d i j hij := by
    show ModuleCat.Hom.hom (A.toCC.d i j) = _
    simp [GCx.toCC, hij]
    rfl
  have hg : (ModuleCat.Hom.hom (A.toCC.sc' i j k).g) = A.d j k hjk := by
    show ModuleCat.Hom.hom (A.toCC.d j k) = _
    simp [GCx.toCC, hjk]
    rfl
  have hrange : LinearMap.range (A.toCC.sc' i j k).moduleCatToCycles =
      (LinearMap.range (ModuleCat.Hom.hom (A.toCC.sc' i j k).f)).comap
        (LinearMap.ker (ModuleCat.Hom.hom (A.toCC.sc' i j k).g)).subtype := by
    ext ⟨x, hx⟩
    simp only [ShortComplex.moduleCatToCycles, LinearMap.mem_range, Submodule.mem_comap,
      Submodule.subtype_apply]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, Subtype.ext hy⟩
  exact (A.toCC.homologyIsoSc' i j k hprev hnext).toLinearEquiv ≪≫ₗ
    ((A.toCC.sc' i j k).moduleCatHomologyIso).toLinearEquiv ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ hrange) ≪≫ₗ hkCongr hf hg

end Glue

section Torsion

variable {R : Type} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- A linear equivalence restricts to the torsion submodules. -/
def torsionEquiv (e : M ≃ₗ[R] N) : torsion R M ≃ₗ[R] torsion R N :=
  LinearEquiv.ofBijective
    ((e.toLinearMap ∘ₗ (torsion R M).subtype).codRestrict _ (fun x => by
      obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp x.2
      refine (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩
      change (a : R) • e x = 0
      rw [← map_smul]
      exact (congrArg e ha).trans (map_zero e)))
    ⟨fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h)), fun y => by
      refine ⟨⟨e.symm y, ?_⟩, Subtype.ext (by simp)⟩
      obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp y.2
      refine (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩
      change (a : R) • e.symm y = 0
      rw [← map_smul]
      exact (congrArg e.symm ha).trans (map_zero e.symm)⟩

end Torsion

section Kummer

variable {K : Type} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
  (W : WeierstrassCurve K) [W.IsElliptic]
  (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n))

open ZInQ.Manuscript.RC53Assist.CentralKummer (compactKummerComplex)

/-- `tK`: the torsion length of `H¹(C_K)` (canonical; depends only on `S, W, hFull`). -/
def kummerTK : ℕ :=
  (Module.length ℤ_[2] (torsion ℤ_[2] ((compactKummerComplex S W hFull).homology 1))).toNat

/-- `hK`: the torsion length of `H²(C_K)`. -/
def kummerHK : ℕ :=
  (Module.length ℤ_[2] (torsion ℤ_[2] ((compactKummerComplex S W hFull).homology 2))).toNat

variable {S W hFull} (hP : KummerPerfect S W hFull)

/-- The model's homology is that of `C_K` (the quasi-isomorphism `j`). -/
def kummerH (n : ℤ) :
    ((kummerModel hP).toGCx.toCC.homology n) ≃ₗ[ℤ_[2]] (compactKummerComplex S W hFull).homology n :=
  have := kummerModelHom_quasiIso hP
  (asIso (HomologicalComplex.homologyMap
    (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC (kummerModelHom hP)) n)).toLinearEquiv

theorem kummerModel_d01 : (kummerModel hP).toGCx.d 0 1 rfl = lin (kummerModel hP).d0 := by
  rfl

theorem kummerModel_d12 : (kummerModel hP).toGCx.d 1 2 rfl = lin (kummerModel hP).d1 := by
  rfl

theorem kummerModel_d23 : (kummerModel hP).toGCx.d 2 3 rfl = lin (kummerModel hP).d2 := by
  rfl

theorem kummerModel_d34 : (kummerModel hP).toGCx.d 3 4 rfl = 0 := by
  rfl

/-- `H¹(M_K) ≃ H¹(C_K)` in matrix form. -/
def kummerH1 : HK (lin (kummerModel hP).d0) (lin (kummerModel hP).d1) ≃ₗ[ℤ_[2]]
    (compactKummerComplex S W hFull).homology 1 :=
  (hkCongr (kummerModel_d01 hP) (kummerModel_d12 hP)).symm ≪≫ₗ
    (ccHomologyEquiv _ 0 1 2 rfl rfl).symm ≪≫ₗ kummerH hP 1

/-- `H²(M_K) ≃ H²(C_K)` in matrix form. -/
def kummerH2 : HK (lin (kummerModel hP).d1) (lin (kummerModel hP).d2) ≃ₗ[ℤ_[2]]
    (compactKummerComplex S W hFull).homology 2 :=
  (hkCongr (kummerModel_d12 hP) (kummerModel_d23 hP)).symm ≪≫ₗ
    (ccHomologyEquiv _ 1 2 3 rfl rfl).symm ≪≫ₗ kummerH hP 2

/-- `H³(M_K) ≃ H³(C_K)` in matrix form (any zero target). -/
def kummerH3 {Z : Type} [AddCommGroup Z] [Module ℤ_[2] Z] :
    HK (lin (kummerModel hP).d2) (0 : _ →ₗ[ℤ_[2]] Z) ≃ₗ[ℤ_[2]]
      (compactKummerComplex S W hFull).homology 3 :=
  hkZeroEquiv _ ≪≫ₗ (hkZeroEquiv _).symm ≪≫ₗ
    (hkCongr (kummerModel_d23 hP) (kummerModel_d34 hP)).symm ≪≫ₗ
    (ccHomologyEquiv _ 2 3 4 rfl rfl).symm ≪≫ₗ kummerH hP 3

theorem length_torsion_kummer_ne_top (hP : KummerPerfect S W hFull) (n : ℤ) :
    Module.length ℤ_[2] (torsion ℤ_[2] ((compactKummerComplex S W hFull).homology n)) ≠ ⊤ := by
  have := hP.finite n
  exact length_torsion_ne_top _

/-- **E: the integral facts on the `C_K` side.** With (5.7b)'s length equality `hdual`, the model
`M_K` has `H¹` of rank one and torsion length `tK`, `H²` of rank one and torsion length `hK`, and
`H³` of length `tK`. -/
theorem kummer_E
    (hdual : Module.length ℤ_[2] ((compactKummerComplex S W hFull).homology 3) =
      Module.length ℤ_[2] (torsion ℤ_[2] ((compactKummerComplex S W hFull).homology 1))) :
    Module.finrank ℤ_[2] (HK (lin (kummerModel hP).d0) (lin (kummerModel hP).d1)) = 1 ∧
      Module.length ℤ_[2] (torsion ℤ_[2] (HK (lin (kummerModel hP).d0) (lin (kummerModel hP).d1)))
        = kummerTK S W hFull ∧
      Module.finrank ℤ_[2] (HK (lin (kummerModel hP).d1) (lin (kummerModel hP).d2)) = 1 ∧
      Module.length ℤ_[2] (torsion ℤ_[2] (HK (lin (kummerModel hP).d1) (lin (kummerModel hP).d2)))
        = kummerHK S W hFull ∧
      Module.length ℤ_[2] (HK (lin (kummerModel hP).d2)
        (0 : _ →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2]))) = kummerTK S W hFull := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(kummerH1 hP).finrank_eq]; exact hP.shape.rank_one
  · rw [(torsionEquiv (kummerH1 hP)).length_eq, kummerTK,
      ENat.natCast_toNat (length_torsion_kummer_ne_top hP 1)]
  · rw [(kummerH2 hP).finrank_eq]; exact hP.shape.rank_two
  · rw [(torsionEquiv (kummerH2 hP)).length_eq, kummerHK,
      ENat.natCast_toNat (length_torsion_kummer_ne_top hP 2)]
  · rw [(kummerH3 hP).length_eq, hdual, kummerTK,
      ENat.natCast_toNat (length_torsion_kummer_ne_top hP 1)]

end Kummer

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
