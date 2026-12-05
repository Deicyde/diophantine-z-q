import ZInQKernel.Contrib.RC53Assist.CalibrationShape.CalibrationDischarge
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.KummerE

/-!
# Central fibre lane, E: the (5.7b) length tie from integral Kummer duality

For the compact central Kummer complex `C = compactCentralComplex D` with cohomology outside
degrees `1..3` zero, main's `IntegralCentralKummerDuality D hfinite` (a homotopy equivalence of the
retained diagonal model `R = centralRetainedGCx D hfinite` with its dual shifted by `3`) gives

  **`central_length_tie`**: `length H³(C) = length (torsion H¹(C))`.

Route: `H³(C) ≅ H³(R) ≅ H³(R^∨[3])`; the latter is the cokernel of the dual of `R⁰ → R¹`, whose
only block is the diagonal presentation `T₁` of `H¹(C)`; so it is the disk cokernel of `T₁`, which
is also the torsion of `H¹(C)` (`DiagonalResolution.moduleEquiv`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open CategoryTheory Module Submodule
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (dualCx)
open ZInQ.Contrib.RC53Assist
open ZInQ.Contrib.RC53Assist.CalibrationModel (DiagonalResolution chosenPresentations
  chosenDiagonalResolution_zero resolutionGCx retainedCentralComparison
  retainedCentralComparison_quasiIso)

section Algebra

variable {R : Type} [CommRing R]

/-- `HK` with an outgoing map into a subsingleton is the cokernel of the incoming map. -/
def hkSubsingletonEquiv {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup M₃] [Module R M₃] [Subsingleton M₃] (f : M₁ →ₗ[R] M₂)
    (g : M₂ →ₗ[R] M₃) : HK f g ≃ₗ[R] (M₂ ⧸ LinearMap.range f) :=
  hkCongr rfl (Subsingleton.elim g 0) ≪≫ₗ hkZeroEquiv f

/-- Torsion of `F × T` with `F` torsion-free and `T` torsion is `T`. -/
def torsionProdEquiv [IsDomain R] {ι T : Type} [AddCommGroup T] [Module R T]
    (hT : Module.IsTorsion R T) : torsion R ((ι → R) × T) ≃ₗ[R] T :=
  (LinearEquiv.ofBijective
    ((LinearMap.inr R (ι → R) T).codRestrict _ (fun t => by
      obtain ⟨a, ha⟩ := hT (x := t)
      exact (Submodule.mem_torsion_iff _).mpr ⟨a, Prod.ext (smul_zero _) ha⟩))
    ⟨fun a b h => congrArg Prod.snd (Subtype.ext_iff.mp h), fun ⟨⟨f, t⟩, hft⟩ => by
      obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp hft
      have hf : f = 0 := by
        funext i
        have := congrFun (congrArg Prod.fst ha) i
        simp only [Prod.smul_fst, Pi.smul_apply, Prod.fst_zero, Pi.zero_apply] at this
        exact (mul_eq_zero.mp this).resolve_left (nonZeroDivisors.coe_ne_zero a)
      subst hf
      exact ⟨t, rfl⟩⟩).symm

end Algebra

section Tie

variable {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ} {hZ : ℤ}
  (D : Calibration.GenuineKummerData K E₀ hZ)
  (hfinite : ∀ n : ℤ,
    Module.Finite ℤ_[2] ((CalibrationIntegral.compactCentralComplex D).homology n))

/-- The diagonal presentations of the cohomology of `C`. -/
abbrev presT (n : ℤ) : DiagonalResolution (R := ℤ_[2])
    ((CalibrationIntegral.compactCentralComplex D).homology n) :=
  chosenPresentations (CalibrationIntegral.compactCentralComplex D) hfinite n

/-- The retained model. -/
abbrev retR : GCx ℤ_[2] := CalibrationShape.centralRetainedGCx D hfinite

/-- The plain coordinates of `R⁰`. -/
abbrev P0 : Type :=
  (Fin (presT D hfinite 0).generators → ℤ_[2]) × (Fin (presT D hfinite 1).relations → ℤ_[2])

/-- The plain coordinates of `R¹`. -/
abbrev P1 : Type :=
  (Fin (presT D hfinite 1).generators → ℤ_[2]) × (Fin (presT D hfinite 2).relations → ℤ_[2])

/-- `R⁰` is its plain coordinates. -/
def eX0 : (retR D hfinite).X 0 ≃ₗ[ℤ_[2]] P0 D hfinite := LinearEquiv.refl ℤ_[2] _

/-- `R¹` is its plain coordinates. -/
def eX1 : (retR D hfinite).X 1 ≃ₗ[ℤ_[2]] P1 D hfinite := LinearEquiv.refl ℤ_[2] _

/-- The only block of `R⁰ → R¹` in plain coordinates. -/
def d01P : P0 D hfinite →ₗ[ℤ_[2]] P1 D hfinite :=
  ((presT D hfinite 1).differential.comp (LinearMap.snd ℤ_[2] _ _)).prod 0

theorem retR_d01 : (retR D hfinite).d 0 1 rfl =
    (eX1 D hfinite).symm.toLinearMap ∘ₗ d01P D hfinite ∘ₗ (eX0 D hfinite).toLinearMap :=
  LinearMap.ext fun _ => rfl

theorem presT_differential_emb (y : Fin (presT D hfinite 1).relations → ℤ_[2])
    (j : Fin (presT D hfinite 1).relations) :
    (presT D hfinite 1).differential y ((presT D hfinite 1).embedding j) =
      (presT D hfinite 1).coefficient j * y j :=
  congrFun (congrArg Prod.snd ((presT D hfinite 1).coordinates_differential y)) j

/-- Evaluate a functional on `R⁰` (in plain coordinates) at the relation basis of `H¹`. -/
def evalP : Module.Dual ℤ_[2] (P0 D hfinite) →ₗ[ℤ_[2]] (Fin (presT D hfinite 1).relations → ℤ_[2]) where
  toFun φ j := φ (0, Pi.single j 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `Dual R⁰ → disk cokernel of T₁`. -/
def dualEvalP : Module.Dual ℤ_[2] (P0 D hfinite) →ₗ[ℤ_[2]] (presT D hfinite 1).DiskCokernel :=
  (LinearMap.range (presT D hfinite 1).diskMap).mkQ ∘ₗ evalP D hfinite

/-- The functional `(g, r) ↦ ∑ yₖ rₖ` on `R⁰`. -/
def relFunP (y : Fin (presT D hfinite 1).relations → ℤ_[2]) : Module.Dual ℤ_[2] (P0 D hfinite) where
  toFun p := ∑ k, y k * p.2 k
  map_add' p q := by
    simp only [Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- The functional `(g, r) ↦ ∑ aₖ g_{emb k}` on `R¹`. -/
def genFunP (a : Fin (presT D hfinite 1).relations → ℤ_[2]) : Module.Dual ℤ_[2] (P1 D hfinite) where
  toFun q := ∑ k, a k * q.1 ((presT D hfinite 1).embedding k)
  map_add' q q' := by
    simp only [Prod.fst_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c q := by
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- The degree-two term of `R^∨[3]` in plain coordinates. -/
def eD2 : ((dualCx (retR D hfinite) 3).X 2) ≃ₗ[ℤ_[2]] Module.Dual ℤ_[2] (P1 D hfinite) :=
  (eX1 D hfinite).symm.dualMap

/-- The degree-three term of `R^∨[3]` in plain coordinates. -/
def eD3 : ((dualCx (retR D hfinite) 3).X 3) ≃ₗ[ℤ_[2]] Module.Dual ℤ_[2] (P0 D hfinite) :=
  (eX0 D hfinite).symm.dualMap

theorem eD3_d23 : (eD3 D hfinite).toLinearMap ∘ₗ ((dualCx (retR D hfinite) 3).d 2 3 rfl) =
    (-sgn 2 • (d01P D hfinite).dualMap) ∘ₗ (eD2 D hfinite).toLinearMap :=
  LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

theorem dualEvalP_surjective : Function.Surjective (dualEvalP D hfinite) := by
  intro z
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  refine ⟨relFunP D hfinite y, ?_⟩
  show Submodule.mkQ _ (evalP D hfinite _) = Submodule.mkQ _ y
  congr 1
  funext j
  show ∑ k, y k * (Pi.single j (1 : ℤ_[2]) : Fin _ → ℤ_[2]) k = y j
  simp [Pi.single_apply]

variable (hout : ∀ n : ℤ, n < 1 ∨ 3 < n →
  Subsingleton ((CalibrationIntegral.compactCentralComplex D).homology n))
include hout

theorem presT_gen_zero : (presT D hfinite 0).generators = 0 := by
  have h := (chosenDiagonalResolution_zero (hfinite 0) (hout 0 (Or.inl (by norm_num)))).1
  dsimp only [presT, chosenPresentations]
  exact h

theorem P0_eq (p : P0 D hfinite) : p = ((0 : Fin (presT D hfinite 0).generators → ℤ_[2]), p.2) := by
  have : Subsingleton (Fin (presT D hfinite 0).generators → ℤ_[2]) := by
    rw [presT_gen_zero D hfinite hout]; infer_instance
  exact Prod.ext (Subsingleton.elim _ _) rfl

theorem ker_dualEvalP :
    LinearMap.ker (dualEvalP D hfinite) = LinearMap.range (d01P D hfinite).dualMap := by
  ext φ
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hφ
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp hφ
    refine ⟨genFunP D hfinite a, LinearMap.ext fun p => ?_⟩
    rw [LinearMap.dualMap_apply, P0_eq D hfinite hout p]
    set r := p.2
    have hr : ((0 : Fin (presT D hfinite 0).generators → ℤ_[2]), r) =
        ∑ j, r j • ((0 : Fin (presT D hfinite 0).generators → ℤ_[2]), Pi.single j (1 : ℤ_[2])) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        simp
      · rw [Prod.snd_sum]
        funext k
        simp [Pi.single_apply]
    conv_rhs => rw [hr]
    rw [map_sum]
    show ∑ k, a k * (presT D hfinite 1).differential r ((presT D hfinite 1).embedding k) =
      ∑ j, φ (r j • ((0 : Fin (presT D hfinite 0).generators → ℤ_[2]), Pi.single j (1 : ℤ_[2])))
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [presT_differential_emb, map_smul, smul_eq_mul]
    have hj := congrFun ha j
    change (presT D hfinite 1).coefficient j * a j = φ (0, Pi.single j 1) at hj
    rw [← hj]
    ring
  · rintro ⟨ψ, rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨fun j => ψ (Pi.single ((presT D hfinite 1).embedding j) 1, 0), ?_⟩
    funext j
    show (presT D hfinite 1).coefficient j * ψ (Pi.single ((presT D hfinite 1).embedding j) 1, 0) =
      ψ (d01P D hfinite (0, Pi.single j 1))
    have hb := (presT D hfinite 1).differential_basis j
    simp only [Pi.basisFun_apply] at hb
    have hd : d01P D hfinite (0, Pi.single j 1) =
        (presT D hfinite 1).coefficient j • (Pi.single ((presT D hfinite 1).embedding j) 1, 0) := by
      show ((presT D hfinite 1).differential (Pi.single j 1), (0 : Fin (presT D hfinite 2).relations
        → ℤ_[2])) = _
      rw [show (presT D hfinite 1).differential (Pi.single j 1) =
        (presT D hfinite 1).coefficient j • Pi.single ((presT D hfinite 1).embedding j) 1 from hb,
        Prod.smul_mk, smul_zero]
    rw [hd, map_smul, smul_eq_mul]

/-- **(5.7b): `length H³(C) = length (torsion H¹(C))`**, from integral Kummer duality. -/
theorem central_length_tie (hdual : CalibrationShape.IntegralCentralKummerDuality D hfinite) :
    Module.length ℤ_[2] ((CalibrationIntegral.compactCentralComplex D).homology 3) =
      Module.length ℤ_[2] (torsion ℤ_[2] ((CalibrationIntegral.compactCentralComplex D).homology 1)) := by
  obtain ⟨e⟩ := hdual
  have := retainedCentralComparison_quasiIso D hfinite
  have := e.quasiIso_hom
  have hsub0 : Subsingleton ((retR D hfinite).X (3 - 4)) :=
    CalibrationShape.centralRetainedGCx_bounded D hfinite hout (3 - 4) (Or.inl (by norm_num))
  have hsub1 : Subsingleton (Module.Dual ℤ_[2] ((retR D hfinite).X (3 - 4))) :=
    ⟨fun f g => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  have hsub : Subsingleton ((dualCx (retR D hfinite) 3).X 4) := hsub1
  have hmap : ((LinearMap.range ((dualCx (retR D hfinite) 3).d 2 3 rfl)).map
      (eD3 D hfinite).toLinearMap) = LinearMap.ker (dualEvalP D hfinite) := by
    rw [ker_dualEvalP D hfinite hout, ← LinearMap.range_comp, eD3_d23,
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
    exact CalibrationShape.range_dual_sign _ 2
  let E : ((CalibrationIntegral.compactCentralComplex D).homology 3) ≃ₗ[ℤ_[2]]
      (presT D hfinite 1).DiskCokernel :=
    (asIso (HomologicalComplex.homologyMap (retainedCentralComparison D hfinite) 3)).toLinearEquiv.symm
      ≪≫ₗ (asIso (HomologicalComplex.homologyMap e.hom 3)).toLinearEquiv
      ≪≫ₗ ccHomologyEquiv (dualCx (retR D hfinite) 3) 2 3 4 rfl rfl
      ≪≫ₗ hkSubsingletonEquiv ((dualCx (retR D hfinite) 3).d 2 3 rfl)
        ((dualCx (retR D hfinite) 3).d 3 4 rfl)
      ≪≫ₗ Submodule.Quotient.equiv _ _ (eD3 D hfinite) hmap
      ≪≫ₗ (dualEvalP D hfinite).quotKerEquivOfSurjective (dualEvalP_surjective D hfinite)
  let E' := torsionEquiv (presT D hfinite 1).moduleEquiv ≪≫ₗ
    torsionProdEquiv (presT D hfinite 1).diskCokernel_torsion
  exact E.length_eq.trans E'.length_eq.symm

end Tie

section Combined

variable {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ} {hZ : ℤ}
  (D : Calibration.GenuineKummerData K E₀ hZ)

/-- **E, assembled at a genuine Kummer datum.** With `hP : KummerPerfect` (P6-a) and main's integral
Kummer duality, the model `M_K = kummerModel hP` has `H¹` of rank one and torsion length `tK`, `H²`
of rank one and torsion length `hK`, and `H³` of length `tK`. -/
theorem kummer_E_central
    (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect D.S (CalibrationIntegral.centralCurve D)
      (CalibrationIntegral.centralFullTorsion D))
    (hdual : CalibrationShape.IntegralCentralKummerDuality D hP.finite) :
    Module.finrank ℤ_[2] (HK (lin (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).d0)
        (lin (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).d1)) = 1 ∧
      Module.length ℤ_[2] (torsion ℤ_[2]
        (HK (lin (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).d0)
          (lin (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).d1)))
        = kummerTK D.S (CalibrationIntegral.centralCurve D) (CalibrationIntegral.centralFullTorsion D) ∧
      Module.finrank ℤ_[2] (HK (lin (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).d1)
        (lin (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).d2)) = 1 ∧
      Module.length ℤ_[2] (torsion ℤ_[2]
        (HK (lin (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).d1)
          (lin (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).d2)))
        = kummerHK D.S (CalibrationIntegral.centralCurve D) (CalibrationIntegral.centralFullTorsion D) ∧
      Module.length ℤ_[2] (HK (lin (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).d2)
        (0 : _ →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2])))
        = kummerTK D.S (CalibrationIntegral.centralCurve D) (CalibrationIntegral.centralFullTorsion D) :=
  kummer_E hP (central_length_tie D hP.finite hP.shape.outside hdual)

end Combined

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
