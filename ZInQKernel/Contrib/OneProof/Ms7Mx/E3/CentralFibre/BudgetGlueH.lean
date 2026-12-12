import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ConeHEquiv
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.Witness3

/-!
# Central fibre lane: `BudgetSrc` of the family limit from homotopy-equivalence cones

The `ConeHEquiv` forms of `budgetSrc_of_cone` / `budgetSrc_of_kummer_cone_len` (interface for
`clrIn` d1: stage cones with a disk homotopy instead of a strict retract), and their non-vacuity.

* **`budgetSrc_of_coneH`**, **`budgetSrc_of_kummer_coneH_len`**: identical interfaces with
  `D : ∀ s, ConeHEquiv (ZMod (2^s)) Q …`;
* `nv_budgetSrc_of_coneH`: the zero family models with the identity cones (`k = 0`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open Filter Module Submodule
open ZInQ.Contrib.OneProof.MsFamilySelmer (FamModels)
open ZInQ.Contrib.OneProof.Ms7E3 (familyLimit)

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
variable {b : ℕ} (M : FamModels b) {Q X0 X1 X2 X3 : Type} [Fintype Q] [DecidableEq Q]
  [Fintype X0] [DecidableEq X0] [Fintype X1] [DecidableEq X1] [Fintype X2] [DecidableEq X2]
  [Fintype X3] [DecidableEq X3]

/-- **`BudgetSrc` of the family limit from homotopy-equivalence stage cones** (any `X` side). -/
theorem budgetSrc_of_coneH
    {xd0 : ∀ s, Matrix X1 X0 (ZMod (2 ^ s))} {xd1 : ∀ s, Matrix X2 X1 (ZMod (2 ^ s))}
    {xd2 : ∀ s, Matrix X3 X2 (ZMod (2 ^ s))}
    (D : ∀ s, ConeHEquiv (ZMod (2 ^ s)) Q (xd0 s) (xd1 s) (xd2 s) ((M.c0 s).map (φcS b s))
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
  have B := (ConeHEquiv.ulim U hU D).budget_of_cone hq hJ h1r h1t h2r h2t h3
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

variable {K : Type} [Field K] [NumberField K]

open ZInQ.Contrib.OneProof.Ms3StageMaps (kummerModel)

/-- **`BudgetSrc` against `M_K` from homotopy-equivalence stage cones**, with the (5.7b) length tie. -/
theorem budgetSrc_of_kummer_coneH_len {S : Set (IsDedekindDomain.HeightOneSpectrum
      (NumberField.RingOfIntegers K))} {W : WeierstrassCurve K} [W.IsElliptic]
    {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)}
    (hP' : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect S W hFull)
    (D : ∀ s, ConeHEquiv (ZMod (2 ^ s)) Q ((kummerModel hP').d0.map (PadicInt.toZModPow s))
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
  refine budgetSrc_of_coneH U hU M D hrk hdisk.1 hdisk.2 ?_ ?_ ?_ ?_ ?_
  · rw [mlim_map_toZModPow, mlim_map_toZModPow]; exact E1r
  · rw [mlim_map_toZModPow, mlim_map_toZModPow]; exact E1t
  · rw [mlim_map_toZModPow, mlim_map_toZModPow]; exact E2r
  · rw [mlim_map_toZModPow, mlim_map_toZModPow]; exact E2t
  · rw [mlim_map_toZModPow]; exact E3

/-- **Non-vacuity of `budgetSrc_of_coneH`** (identity cones as homotopy equivalences, `k = 0`). -/
theorem nv_budgetSrc_of_coneH (b : ℕ) : BudgetSrc (familyLimit (trivFam b) U hU) 0 0 0 0 := by
  have hz : (fun s => φcS b s 0) = (0 : ∀ s, ZMod (2 ^ s)) := funext fun s => map_zero _
  have e0 : mlim U hU (fun s => ((trivFam b).c0 s).map (φcS b s)) = 0 := by
    funext i j
    show ulimZ U hU (fun s => φcS b s 0) = 0
    rw [hz, map_zero]
  have e1 : mlim U hU (fun s => ((trivFam b).P s).map (φcS b s)) = 0 := by
    funext i j
    show ulimZ U hU (fun s => φcS b s 0) = 0
    rw [hz, map_zero]
  have e2 : mlim U hU (fun s => ((trivFam b).U s).map (φcS b s)) = 0 := by
    funext i j
    show ulimZ U hU (fun s => φcS b s 0) = 0
    rw [hz, map_zero]
  have : IsEmpty (Fin (trivFam b).m2) := (Fin.isEmpty' : IsEmpty (Fin 0))
  refine budgetSrc_of_coneH U hU (trivFam b)
    (fun s => (idCone (((trivFam b).c0 s).map (φcS b s)) (((trivFam b).P s).map (φcS b s))
      (((trivFam b).U s).map (φcS b s))).toHEquiv) (Nat.zero_le _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Subsingleton.elim _ _
  · rw [length_quot_empty]
    exact zero_le
  · exact (hk00_finrank' e0 e1).trans (by show Fintype.card (Fin 0 ⊕ Unit ⊕ Fin 0) = 1; decide)
  · exact hk00_torsion' e0 e1
  · exact (hk00_finrank' e1 e2).trans (by show Fintype.card (Fin 0 ⊕ Unit ⊕ Fin 0) = 1; decide)
  · exact hk00_torsion' e1 e2
  · exact hk0_top' e2

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
