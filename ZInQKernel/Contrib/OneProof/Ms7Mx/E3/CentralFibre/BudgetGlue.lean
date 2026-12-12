import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.FamilyBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ConeLimit
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ULimZn
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.Disk
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.KummerDual

/-!
# Central fibre lane: `BudgetSrc` of the family limit from stagewise cones

* **`budgetSrc_of_cone`**: stagewise cone retracts over `ℤ/2^s` whose `Y` side is the stage
  central complex `φcS (M.c0 s), φcS (M.P s), φcS (M.U s)` of the family models, with an injective
  limit `qd` of cokernel length `≤ 2 c_E`, a rank count, and the `X`-side facts (rank one /
  torsion `tK` in degree one, rank one / torsion `hK` in degree two, length `tK` in degree three),
  give `BudgetSrc (familyLimit M U hU) dK hK cE tK`.
* **`budgetSrc_of_kummer_cone`**: the same with `X = M_K = kummerModel hP` (reduced mod `2^s`),
  the `X`-side facts from E (`kummer_E_central`: `hP` and main's integral Kummer duality), and
  the limit disk from a stagewise cokernel bound (`disk_bound_of_stage`, `disk_of_stage_bound`).
  Here `tK = kummerTK`, `hK = kummerHK` are the torsion lengths of `C_K` itself.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open Filter Module Submodule
open ZInQ.Contrib.OneProof.MsFamilySelmer (FamModels)
open ZInQ.Contrib.OneProof.Ms7E3 (familyLimit)
open ZInQ.Contrib.RC53Assist

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)

/-- `mlimZn` of the transported stage matrices is `mlim`. -/
theorem mlimZn_znSymm {m n : Type} (A : ∀ s, Matrix m n (ZMod (2 ^ s))) :
    mlimZn U hU (fun s => (A s).map (znEquiv s).symm) = mlim U hU A := by
  funext i j
  show ulimZ U hU (fun s => znEquiv s ((znEquiv s).symm (A s i j))) = ulimZ U hU (fun s => A s i j)
  simp only [RingEquiv.apply_symm_apply]

variable {b : ℕ} (M : FamModels b) {Q X0 X1 X2 X3 : Type} [Fintype Q] [DecidableEq Q]
  [Fintype X0] [DecidableEq X0] [Fintype X1] [DecidableEq X1] [Fintype X2] [DecidableEq X2]
  [Fintype X3] [DecidableEq X3]

/-- **`BudgetSrc` of the family limit from stagewise cones** (any `X` side). -/
theorem budgetSrc_of_cone
    {xd0 : ∀ s, Matrix X1 X0 (ZMod (2 ^ s))} {xd1 : ∀ s, Matrix X2 X1 (ZMod (2 ^ s))}
    {xd2 : ∀ s, Matrix X3 X2 (ZMod (2 ^ s))}
    (D : ∀ s, ConeRetract (ZMod (2 ^ s)) Q (xd0 s) (xd1 s) (xd2 s) ((M.c0 s).map (φcS b s))
      ((M.P s).map (φcS b s)) ((M.U s).map (φcS b s)))
    {dK hK cE tK : ℕ} (hrk : M.m0 + M.m1 + M.m2 ≤ dK + 5)
    (hq : LinearMap.ker (lin (mlim U hU fun s => (D s).qd)) = ⊥)
    (hJ : Module.length ℤ_[2]
      ((Q → ℤ_[2]) ⧸ LinearMap.range (lin (mlim U hU fun s => (D s).qd))) ≤ 2 * cE)
    (h1r : Module.finrank ℤ_[2] (HK (lin (mlim U hU xd0)) (lin (mlim U hU xd1))) = 1)
    (h1t : Module.length ℤ_[2] (torsion ℤ_[2] (HK (lin (mlim U hU xd0)) (lin (mlim U hU xd1))))
      = tK)
    (h2r : Module.finrank ℤ_[2] (HK (lin (mlim U hU xd1)) (lin (mlim U hU xd2))) = 1)
    (h2t : Module.length ℤ_[2] (torsion ℤ_[2] (HK (lin (mlim U hU xd1)) (lin (mlim U hU xd2))))
      = hK)
    (h3 : Module.length ℤ_[2] (HK (lin (mlim U hU xd2))
      (0 : (X3 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2]))) = tK) :
    BudgetSrc (familyLimit M U hU) dK hK cE tK := by
  have B := budget_of_cone (ConeRetract.ulim U hU D) hq hJ h1r h1t h2r h2t h3
  obtain ⟨H1C, H2C, J, H3C, i1, i2, i3, i4, i5, i6, i7, i8, e, i, j, δ, l, hex, ht1, ht3, ht2,
    hj, hr1, hr2⟩ := B
  have e0 := congrArg lin (cd0_familyLimit U hU M)
  have e1 := congrArg lin (cd1_familyLimit U hU M)
  have e2 := congrArg lin (cd2_familyLimit U hU M)
  let ψ1 : Hc1 (familyLimit M U hU) ≃ₗ[ℤ_[2]] _ := hkCongr e0 e1
  let ψ2 : _ ≃ₗ[ℤ_[2]] Hc2 (familyLimit M U hU) := (hkCongr e1 e2).symm
  let ψ3 : _ ≃ₗ[ℤ_[2]] Hc3 (familyLimit M U hU) :=
    (hkCongr e2 (rfl : (0 : (Fin M.m2 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 0 → ℤ_[2])) = 0)).symm
  exact ⟨hrk, H1C, H2C, J, H3C, i1, i2, i3, i4, i5, i6, i7, i8, ψ1 ≪≫ₗ e, ψ2.toLinearMap ∘ₗ i,
    j ∘ₗ ψ2.symm.toLinearMap, δ, ψ3.toLinearMap ∘ₗ l, five_conj ψ2 ψ3 hex, ht1, ht3, ht2, hj,
    hr1, hr2⟩

variable {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ} {hZ : ℤ}
  (G : Calibration.GenuineKummerData K E₀ hZ)
  (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect G.S (CalibrationIntegral.centralCurve G)
    (CalibrationIntegral.centralFullTorsion G))

open ZInQ.Contrib.OneProof.Ms3StageMaps (kummerModel)

/-- **`BudgetSrc` against `M_K` at any `(S, W, hFull)`**, with the (5.7b) length tie `hlen` as
input (from `central_length_tie`, transported to the curve at hand). -/
theorem budgetSrc_of_kummer_cone_len {S : Set (IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers K))} {W : WeierstrassCurve K} [W.IsElliptic]
    {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)}
    (hP' : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect S W hFull)
    (D : ∀ s, ConeRetract (ZMod (2 ^ s)) Q ((kummerModel hP').d0.map (PadicInt.toZModPow s))
      ((kummerModel hP').d1.map (PadicInt.toZModPow s))
      ((kummerModel hP').d2.map (PadicInt.toZModPow s)) ((M.c0 s).map (φcS b s))
      ((M.P s).map (φcS b s)) ((M.U s).map (φcS b s)))
    (hlen : Module.length ℤ_[2]
        ((ZInQ.Manuscript.RC53Assist.CentralKummer.compactKummerComplex S W hFull).homology 3) =
      Module.length ℤ_[2] (torsion ℤ_[2]
        ((ZInQ.Manuscript.RC53Assist.CentralKummer.compactKummerComplex S W hFull).homology 1)))
    {dK cE : ℕ} (hrk : M.m0 + M.m1 + M.m2 ≤ dK + 5)
    (hb : ∀ᶠ s in U, Module.length ℤ_[2] ((Q → Zn s) ⧸
      LinearMap.range (linS s (((D s).qd).map (znEquiv s).symm))) ≤ 2 * cE) :
    BudgetSrc (familyLimit M U hU) dK (kummerHK S W hFull) cE (kummerTK S W hFull) := by
  have hdisk := disk_of_stage_bound (mlim U hU fun s => (D s).qd)
    (by
      have h := disk_bound_of_stage U hU (fun s => ((D s).qd).map (znEquiv s).symm) hb
      rw [mlimZn_znSymm] at h
      exact h)
  obtain ⟨E1r, E1t, E2r, E2t, E3⟩ := kummer_E hP' hlen
  refine budgetSrc_of_cone U hU M D hrk hdisk.1 hdisk.2 ?_ ?_ ?_ ?_ ?_
  · rw [mlim_map_toZModPow, mlim_map_toZModPow]; exact E1r
  · rw [mlim_map_toZModPow, mlim_map_toZModPow]; exact E1t
  · rw [mlim_map_toZModPow, mlim_map_toZModPow]; exact E2r
  · rw [mlim_map_toZModPow, mlim_map_toZModPow]; exact E2t
  · rw [mlim_map_toZModPow]; exact E3

/-- **`BudgetSrc` of the family limit from stagewise cones against `M_K`.** The `X` side is si's
finite free model `M_K = kummerModel hP` reduced modulo `2^s`; `hdual` is main's integral Kummer
duality; `hb` is the stagewise bound on the cokernel of `qd`; `hrk` the rank count. -/
theorem budgetSrc_of_kummer_cone
    (D : ∀ s, ConeRetract (ZMod (2 ^ s)) Q ((kummerModel hP).d0.map (PadicInt.toZModPow s))
      ((kummerModel hP).d1.map (PadicInt.toZModPow s))
      ((kummerModel hP).d2.map (PadicInt.toZModPow s)) ((M.c0 s).map (φcS b s))
      ((M.P s).map (φcS b s)) ((M.U s).map (φcS b s)))
    (hdual : CalibrationShape.IntegralCentralKummerDuality G hP.finite)
    {dK cE : ℕ} (hrk : M.m0 + M.m1 + M.m2 ≤ dK + 5)
    (hb : ∀ᶠ s in U, Module.length ℤ_[2] ((Q → Zn s) ⧸
      LinearMap.range (linS s (((D s).qd).map (znEquiv s).symm))) ≤ 2 * cE) :
    BudgetSrc (familyLimit M U hU) dK
      (kummerHK G.S (CalibrationIntegral.centralCurve G) (CalibrationIntegral.centralFullTorsion G))
      cE
      (kummerTK G.S (CalibrationIntegral.centralCurve G) (CalibrationIntegral.centralFullTorsion G)) := by
  have hdisk := disk_of_stage_bound (mlim U hU fun s => (D s).qd)
    (by
      have h := disk_bound_of_stage U hU (fun s => ((D s).qd).map (znEquiv s).symm) hb
      rw [mlimZn_znSymm] at h
      exact h)
  obtain ⟨E1r, E1t, E2r, E2t, E3⟩ := kummer_E_central G hP hdual
  refine budgetSrc_of_cone U hU M D hrk hdisk.1 hdisk.2 ?_ ?_ ?_ ?_ ?_
  · rw [mlim_map_toZModPow, mlim_map_toZModPow]; exact E1r
  · rw [mlim_map_toZModPow, mlim_map_toZModPow]; exact E1t
  · rw [mlim_map_toZModPow, mlim_map_toZModPow]; exact E2r
  · rw [mlim_map_toZModPow, mlim_map_toZModPow]; exact E2t
  · rw [mlim_map_toZModPow]; exact E3

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
