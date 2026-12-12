import ZInQKernel.Contrib.OneProof.Ms7Mx.CalB.HPcSpec
import ZInQKernel.Contrib.OneProof.Ms7Mx.CalB.AssemblyA

/-!
# `cal`'s field `hPc` up to a 2-adic unit, from the central specialization valuation

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 4041–4080).

* `exists_unit_mul_eq` (PROVED): if `v₂ d + v₂ c = v₂ q` in `ℚ₂`, then `ε c d = q` for a unit
  `ε ∈ ℤ₂ˣ`.
* `adjugate_fromBlocks_zero` (PROVED): for `D_K = (0)₁`, the adjugate of
  `[[D_K, 0], [0, D]]` is `det D` at `(inl 0, inl 0)` and zero elsewhere.
* **`centralPrimitiveModelAt_unit_of_specVal`** (PROVED): `CentralSpecValAt zK wK DW u` gives
  `∃ ε : ℤ_[2]ˣ, CentralPrimitiveModelAt calDK zK wK DW (ε • u)`. Only the valuation identity is
  used.
* `hPc_unit_of_specVal` (PROVED): the same at every `t`-expansion of a slot's primitive
  coordinate.
* **`cal_hPc_unit`** (PROVED): `cal`'s field `hPc` in unit form, at the data of `CalPendingAtA`
  (`D_K = calDK`, `z_K = calZK (calZ … pt)`, `w_K = calWK (calZ … pt)`, `D_W = calDWA …`), from
  `CentralSpecValAt` at every `t`-expansion of the slot's primitive coordinate.
* `centralSpecValAt_one` (PROVED): a witness of `CentralSpecValAt` (non-vacuity).

Kinds: PROVED. Standard axioms. Input: the named statement `CentralSpecValAt` (no other).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalB.HPc

open Matrix
open ZInQ.Manuscript.RC (central v2)
open ZInQ.Contrib.CloudB3RC53.CommonCoordinate (IsCoordOn adjugate_fromBlocks_inl_inl)
open ZInQ.Contrib.OneProof.Ms3Calibration (CentralPrimitiveModelAt)
open ZInQ.Contrib.OneProof.Ms7Mx.CalB.ClusterC (calDK calZK calWK calDK_central_adjugate_ne_zero)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (central_det)

/-- **A unit from the valuation identity**: `v₂ d + v₂ c = v₂ q` gives `ε c d = q` with
`ε ∈ ℤ₂ˣ`. PROVED. -/
theorem exists_unit_mul_eq (d c q : ℚ_[2]) (h : v2 d + v2 c = v2 q) :
    ∃ ε : ℤ_[2]ˣ, ((ε : ℤ_[2]) : ℚ_[2]) * c * d = q := by
  have hmul : v2 (d * c) = v2 q := by
    rw [← h]
    simp only [v2, AddValuation.map_mul]
  by_cases hdc : d * c = 0
  · refine ⟨1, ?_⟩
    have hq : q = 0 := by
      have h0 : v2 q = ⊤ := by
        rw [← hmul, hdc]
        simp [v2]
      simpa [v2] using h0
    rw [hq, Units.val_one, PadicInt.coe_one, one_mul, mul_comm, hdc]
  · have hq : q ≠ 0 := by
      intro hq
      apply hdc
      have h0 : v2 (d * c) = ⊤ := by
        rw [hmul, hq]
        simp [v2]
      simpa [v2] using h0
    have hr0 : q / (d * c) ≠ 0 := div_ne_zero hq hdc
    have hrq : q / (d * c) * (d * c) = q := div_mul_cancel₀ q hdc
    have hvr : v2 (q / (d * c)) = 0 := by
      have h1 : v2 (q / (d * c)) + v2 (d * c) = v2 (d * c) := by
        have e : v2 (q / (d * c) * (d * c)) = v2 q := congrArg v2 hrq
        have e2 : v2 (q / (d * c) * (d * c)) = v2 (q / (d * c)) + v2 (d * c) := by
          simp only [v2]
          exact AddValuation.map_mul _ _ _
        rw [← e2, e, hmul]
      have hne : v2 (d * c) ≠ ⊤ := by simpa [v2] using hdc
      have hr' : v2 (q / (d * c)) ≠ ⊤ := by simpa [v2] using hr0
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hne
      obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hr'
      rw [← ha, ← hb] at h1
      rw [← hb]
      have hba : b + a = a := by exact_mod_cast h1
      have hb0 : b = 0 := by omega
      rw [hb0]
      rfl
    have hval : (q / (d * c)).valuation = 0 := by
      have happ : Padic.addValuation (q / (d * c)) = (((q / (d * c)).valuation : ℤ) : WithTop ℤ) :=
        Padic.addValuation.apply hr0
      have h2 : (((q / (d * c)).valuation : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) := by
        rw [← happ]
        exact hvr
      exact_mod_cast h2
    have hnorm : ‖q / (d * c)‖ = 1 := by
      rw [Padic.norm_eq_zpow_neg_valuation hr0, hval]
      simp
    refine ⟨PadicInt.mkUnits hnorm, ?_⟩
    rw [PadicInt.mkUnits_eq, mul_assoc, mul_comm c d]
    exact hrq

/-- **The adjugate of `[[0₁, 0], [0, D]]`**: `det D` at `(inl 0, inl 0)`, zero elsewhere.
PROVED. -/
theorem adjugate_fromBlocks_zero {K : Type*} [CommRing K] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (D : Matrix κ κ K) (a b : Fin 1 ⊕ κ) :
    (fromBlocks (0 : Matrix (Fin 1) (Fin 1) K) 0 0 D).adjugate a b =
      if a = Sum.inl 0 ∧ b = Sum.inl 0 then D.det else 0 := by
  rcases a with a | a <;> rcases b with b | b
  · rw [adjugate_fromBlocks_inl_inl, adjugate_fin_one]
    obtain rfl := Fin.fin_one_eq_zero a
    obtain rfl := Fin.fin_one_eq_zero b
    simp
  · rw [adjugate_apply]
    simp only [reduceCtorEq, and_false, ite_false]
    apply det_eq_zero_of_row_eq_zero (Sum.inl 0)
    intro k
    rw [updateRow_ne (by simp)]
    rcases k with k | k <;> simp
  · rw [adjugate_apply]
    simp only [reduceCtorEq, false_and, ite_false]
    apply det_eq_zero_of_column_eq_zero (Sum.inl 0)
    intro k
    rcases k with k | k
    · rw [Fin.fin_one_eq_zero k, Fin.fin_one_eq_zero b, updateRow_self]
      simp
    · rw [updateRow_ne (by simp)]
      simp
  · rw [adjugate_apply]
    simp only [reduceCtorEq, false_and, ite_false]
    apply det_eq_zero_of_row_eq_zero (Sum.inl 0)
    intro k
    rw [updateRow_ne (by simp)]
    rcases k with k | k <;> simp

/-- `central (ε • u) = ε · central u` for `ε ∈ ℤ₂ˣ`. PROVED. -/
theorem central_units_smul (ε : ℤ_[2]ˣ) (u : PowerSeries ℚ_[2]) :
    central (ε • u) = ((ε : ℤ_[2]) : ℚ_[2]) * central u := by
  rw [Units.smul_def]
  simp only [central, PowerSeries.coeff_smul]
  rw [Algebra.smul_def]
  rfl

/-- **The central model up to a unit, from the central specialization valuation.** Only the
valuation identity (`h.2`) is used. PROVED. -/
theorem centralPrimitiveModelAt_unit_of_specVal {κ : Type} [Fintype κ] [DecidableEq κ]
    (zK wK : Fin 1 → PowerSeries ℚ_[2]) (DW : Matrix κ κ (PowerSeries ℚ_[2]))
    (u : PowerSeries ℚ_[2]) (h : CentralSpecValAt zK wK DW u) :
    ∃ ε : ℤ_[2]ˣ, CentralPrimitiveModelAt calDK zK wK DW (ε • u) := by
  obtain ⟨ε, hε⟩ := exists_unit_mul_eq (central DW.det) (central u)
    (central (zK 0) * central (wK 0)) h.2
  refine ⟨ε, calDK_central_adjugate_ne_zero, 0,
    Sum.elim (fun i => central (zK i)) 0, Sum.elim (fun i => central (wK i)) 0,
    fun i => rfl, fun i => rfl, ?_⟩
  have hDK : calDK.map central = 0 := by
    ext i j
    simp [calDK, central]
  rw [hDK]
  unfold IsCoordOn
  ext a b
  rw [Matrix.smul_apply, adjugate_fromBlocks_zero, vecMulVec_apply, central_units_smul,
    ← central_det]
  rcases a with a | a <;> rcases b with b | b
  · obtain rfl := Fin.fin_one_eq_zero a
    obtain rfl := Fin.fin_one_eq_zero b
    simp only [Sum.elim_inl, and_self, ite_true, smul_eq_mul]
    rw [← hε]
  · simp
  · simp
  · simp

/-- **At every `t`-expansion of a slot's primitive coordinate.** PROVED. -/
theorem hPc_unit_of_specVal {Λ : Type*} [CommRing Λ] {κ : Type} [Fintype κ] [DecidableEq κ]
    (IsT : Λ → PowerSeries ℚ_[2] → Prop) (U : Λ)
    (zK wK : Fin 1 → PowerSeries ℚ_[2]) (DW : Matrix κ κ (PowerSeries ℚ_[2]))
    (hS : ∀ u : PowerSeries ℚ_[2], IsT U u → CentralSpecValAt zK wK DW u) :
    ∀ u : PowerSeries ℚ_[2], IsT U u →
      ∃ ε : ℤ_[2]ˣ, CentralPrimitiveModelAt calDK zK wK DW (ε • u) :=
  fun u hu => centralPrimitiveModelAt_unit_of_specVal zK wK DW u (hS u hu)

/-- **Non-vacuity of `CentralSpecValAt`**: the unit model `z_K = w_K = 1`, `D_W = 1`, `u = 1`.
PROVED. -/
theorem centralSpecValAt_one :
    CentralSpecValAt (fun _ => 1) (fun _ => 1) (1 : Matrix (Fin 1) (Fin 1) (PowerSeries ℚ_[2]))
      1 := by
  refine ⟨?_, ?_⟩
  · simp [central]
  · simp [central, v2]

section Cal

open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Contrib.OneProof.MsCalibration
open ZInQ.Contrib.OneProof.Ms3Calibration
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Mx.CalB.Assembly

/-- **`cal`'s field `hPc` up to a 2-adic unit**, at the data of `CalPendingAtA` (binders in the
same order), from `CentralSpecValAt` at every `t`-expansion of the slot's primitive coordinate.
PROVED. -/
theorem cal_hPc_unit {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    (pkg : GenuineSelmerPackageE W) (B : CalibrationBookProps)
    (hc : CompanionFacts W.toRCData) (vL : ℤ) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBoundE pkg cE) (hPr : PackagePresentationsE pkg)
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hK1 : KummerCorankOneGlue)
    (hMW : ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (h1 : AnalyticRank (Etw ℓ (F.h x)) 1)
    (h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0)
    (hmov : 2 ≤ (placesOf (QuadraticField W.toRCData.kfin)
      ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ)).ncard)
    (pt : ZInQ.Manuscript.RC.CalPoint.CentralPointData (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))
      (hdiv_of_support (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))
        (genuineKummerDataAt_support (K := QuadraticField W.toRCData.kfin) ℓ (F.h x) 1 hℓ.1
          (fam_h_ne_zero hF.1 x) one_ne_zero))
      (W.toRCData.jrc (F.h x) W.toRCData.kfin) vL)
    (hS : ∀ u : PowerSeries ℚ_[2], IsTExpansion ((pkg.fam Co Ce F hF).addr x).uPrim u →
      CentralSpecValAt
        (ZInQ.Contrib.OneProof.Ms7Mx.CalB.ClusterC.calZK
          (calZ pkg B hc vL cE hN hT hPr Pr hK1 hMW hℓ hF x h1 h0 pt))
        (ZInQ.Contrib.OneProof.Ms7Mx.CalB.ClusterC.calWK
          (calZ pkg B hc vL cE hN hT hPr Pr hK1 hMW hℓ hF x h1 h0 pt))
        (calDWA pkg hc cE hF x hmov) u) :
    ∀ u : PowerSeries ℚ_[2], IsTExpansion ((pkg.fam Co Ce F hF).addr x).uPrim u →
      ∃ ε : ℤ_[2]ˣ, CentralPrimitiveModelAt ZInQ.Contrib.OneProof.Ms7Mx.CalB.ClusterC.calDK
        (ZInQ.Contrib.OneProof.Ms7Mx.CalB.ClusterC.calZK
          (calZ pkg B hc vL cE hN hT hPr Pr hK1 hMW hℓ hF x h1 h0 pt))
        (ZInQ.Contrib.OneProof.Ms7Mx.CalB.ClusterC.calWK
          (calZ pkg B hc vL cE hN hT hPr Pr hK1 hMW hℓ hF x h1 h0 pt))
        (calDWA pkg hc cE hF x hmov) (ε • u) :=
  fun u hu => centralPrimitiveModelAt_unit_of_specVal _ _ _ u (hS u hu)

end Cal

end ZInQ.Contrib.OneProof.Ms7Mx.CalB.HPc
