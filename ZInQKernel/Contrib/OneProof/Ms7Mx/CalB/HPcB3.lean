import ZInQKernel.Contrib.OneProof.Ms7Mx.CalB.HPcSpec
import ZInQKernel.Contrib.OneProof.Ms7Mx.CalB.HPcSpecB
import ZInQKernel.Contrib.OneProof.Ms7Mx.CalB.HPcBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.CalB.AssemblyA
import ZInQKernel.Contrib.OneProof.Ms7Mx.CalB.Rc.CalGapMain
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_EmptyChain_Cal

/-!
# `CentralSpecValAt` at `cal`'s data from the per-slot primitive valuation (hPc-B, B3)

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 4041–4080).

* `centralSpecValAt_of_slotPrimVal` (PROVED, generic): `SlotPrimValAt uP j vL vm gA sA vN ω` with
  `vN = v₂(r + 1 − χ a)`, the central quotient length `v₂ det D_W(0) = 2 vN + 4 ω`, the Kummer
  valuation `v₂ u_K(0) = 2(j + v_L + v_m) + disks` and `z_K(0) w_K(0) = u_K(0)` give
  `CentralSpecValAt z_K w_K D_W u` at every `t`-expansion `u` of `uP`.
* `cal_lengthGap` (PROVED): the central quotient length of `calDWA` (c-B's
  `calDW_lengthGap_main` at `cal`'s presentations).
* `cal_kummerValuation` (PROVED): the Kummer valuation of `calUK (calZ … pt)`, by main's
  `KummerCoordinateBlockR.leafHK` at the Kummer point inputs of `cal`'s data.
* **`cal_centralSpecValAt`** (PROVED): `CentralSpecValAt` at `cal`'s data, from `SlotPrimValAt` at
  the frozen integers.

Kinds: PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalB.HPc

open ZInQ.Manuscript.RC (central v2)
open ZInQ.Manuscript.RC.Central (diskContribution)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (CentralQuotientLengthGap)

/-- **`CentralSpecValAt` from the per-slot primitive valuation**, the central quotient length and
the Kummer valuation. PROVED. -/
theorem centralSpecValAt_of_slotPrimVal {κ : Type} [Fintype κ] [DecidableEq κ]
    (uP : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda)
    (zK wK : Fin 1 → PowerSeries ℚ_[2]) (uK : PowerSeries ℚ_[2])
    (DW : Matrix κ κ (PowerSeries ℚ_[2])) (r : ℕ) (a χ : ℤ) (ω : ℕ) (j vL vm gA sA : ℤ)
    (hS : SlotPrimValAt uP j vL vm gA sA ((padicValInt 2 ((r : ℤ) + 1 - χ * a) : ℕ) : ℤ)
      ((ω : ℕ) : ℤ))
    (hlen : CentralQuotientLengthGap DW r a χ ω)
    (hK : v2 (central uK) = ((j + vL + vm + (j + vL + vm) + (diskContribution 1 gA +
      diskContribution 2 sA + diskContribution 3 gA) : ℤ) : WithTop ℤ))
    (hzw : central (zK 0) * central (wK 0) = central uK) :
    ∀ u : PowerSeries ℚ_[2], ZInQ.Manuscript.RC.Wiring.IsTExpansion uP u →
      CentralSpecValAt zK wK DW u := by
  intro u hu
  have hv := hS u hu
  refine ⟨?_, ?_⟩
  · intro h0
    rw [h0] at hv
    simp [v2] at hv
  · rw [hzw, hK, hv]
    unfold CentralQuotientLengthGap at hlen
    rw [hlen, ← WithTop.coe_add]
    congr 1
    simp only [ZInQ.Manuscript.RC.Wiring.primValuation, diskContribution]
    ring

section Cal

open NumberField IsDedekindDomain Matrix
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Contrib.OneProof.MsCalibration
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.CloudB3RC53.Calibration
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData centralChar isLocallyQuadAt_centralChar
  localTateMatrix MovingPrimeData)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape)
open ZInQ.Manuscript.RC.CalPoint (CentralPointData centralClassFunctional bookDuality
  KummerPointInputs)
open ZInQ.Manuscript.RC.Wiring.KmIdent (CentralClassFunctional)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint finite_central_torsion)
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (UnramifiedQuotientPrint ActiveQuotientPrint
  GoodReductionV IsArithFrobenius)
open ZInQ.Manuscript.RC.KummerMaps (localTwist)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (TateInertiaTrivialPrint)
open ZInQ.Contrib.OneProof.Ms3Calibration
open ZInQ.Contrib.OneProof.Ms3Interface (cal3ShapeNB curve_mul_isElliptic)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerLinkTie link_of_tie)
open ZInQ.Contrib.OneProof.Ms4Final (diskArith_of_pinned)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Mx.CalB.ClusterC
open ZInQ.Contrib.OneProof.Ms7Mx.CalB.Assembly
open ZInQ.Contrib.OneProof.Ms7Mx.CalB.Local (calPl calDW cal_hgood cal_hgood' cal_hgooda cal_hval
  cal_hσ cal_hσ' cal_hId not_dvd_three_mul_of_S0_subset mem_Q_of_prime_dvd_h calDW_lengthGap_main)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The central quotient length of `calDWA`**: c-B's `calDW_lengthGap_main` at `cal`'s places,
moving-prime data, Frobenius lift and produced presentations. PROVED. -/
theorem cal_lengthGap (pkg : GenuineSelmerPackageE W) (B : CalibrationBookProps)
    (q28 : ZInQ.Contrib.OneProof.Ms7E24.MilneADT_I_2_8_p26)
    (hc : CompanionFacts W.toRCData) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBoundE pkg cE) (hPr : PackagePresentationsE pkg)
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hS0 : S0 ℓ ⊆ W.toRCData.S)
    (hIn : TateInertiaTrivialPrint) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (hmov : 2 ≤ (placesOf (QuadraticField W.toRCData.kfin)
      ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ)).ncard) :
    CentralQuotientLengthGap (calDWA pkg hc cE hF x hmov) ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
      (aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)))
      (chiSign ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)) ((pkg.fam Co Ce F hF).Ψ.r_prime (cE + 1))
        (F.h x))
      (omega (F.h x)) := by
  have hx0 : F.h x ≠ 0 := fam_h_ne_zero hF.1 x
  have hK : Module.finrank ℚ (QuadraticField W.toRCData.kfin) = 2 :=
    finrank_quadraticField hc.neg
  have hr := (pkg.fam Co Ce F hF).Ψ.r_prime (cE + 1)
  have hgood6 := rmov_not_dvd (pkg := pkg) (cE := cE) hN hF x
  have hr2 : (pkg.fam Co Ce F hF).Ψ.r (cE + 1) ≠ 2 :=
    ne_two_of_not_dvd_six (m := F.h x * ℓ) (by rw [← mul_assoc]; exact hgood6)
  have hQ := not_dvd_three_mul_of_S0_subset hℓ.1.ne' hS0 hF.1
  let P := (calPlA pkg hc cE hF x hmov).toLocalPlaces ℓ hx0
  exact calDW_lengthGap_main hK.le P
    (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE (cE + 1)
      (by omega) (hPr Co Ce F hF (cE + 1)).some (hT Co Ce F hF (cE + 1))).1
    (frobLift _ P.wmov.1) (frobLift_spec _ _)
    (localPresentations_genuine_of_inertia hK P
      (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE (cE + 1)
        (by omega) (hPr Co Ce F hF (cE + 1)).some (hT Co Ce F hF (cE + 1))).1
      (frobLift _ P.wmov.1) (frobLift _ P.wmov'.1) (frobLift_spec _ _) (frobLift_spec _ _)
      (cal_hU B q28 hc hN hF x hmov) (cal_hU' B q28 hc hN hF x hmov)
      (two_not_mem_of_odd_prime_mem P.wmov.1 hr hr2 P.hwmov)
      (two_not_mem_of_odd_prime_mem P.wmov'.1 hr hr2 P.hwmov')
      (cal_hgood W hc hF x hr hmov hgood6) (cal_hgood' W hc hF x hr hmov hgood6)
      (cal_hσ W hc hF x hr hmov) (cal_hσ' W hc hF x hr hmov)
      (cal_hActive B q28 hc hℓ hS0 hF x hmov)
      (fun a => by
        obtain ⟨p, hp, hd, hpa⟩ := P.hact_above a
        exact two_not_mem_of_odd_prime_mem (P.act a).1 hp
          (prime_dvd_fam_h_ne_two hF.1 x hp hd) hpa)
      (cal_hgooda W hc hF x hmov hQ)
      (by
        rw [P.hW]
        exact card_two_torsion_K ℓ hℓ.1 _ _)
      (cal_hval W hc hF x hmov) (cal_hId W hc hF x hmov) hIn)
    (hr.odd_of_ne_two hr2)

/-- **The Kummer valuation of `calUK (calZ … pt)`**: main's `KummerCoordinateBlockR.leafHK` at the
Kummer point inputs of `cal`'s data (as `CalibrationModelUC.toKummer` and
`Ms6AddressInputsNB.toUTC` build them): `v₂ u_K(0) = 2(j + v_L + v₂ m) + disks`, with
`j = j_rc(h_x, k)`, `m = a_r − 2χ`, `t_A = #E^{(h)}(K)_tors` and `#Ш = calShaA`. PROVED. -/
theorem cal_kummerValuation (pkg : GenuineSelmerPackageE W) (B : CalibrationBookProps)
    (hc : CompanionFacts W.toRCData) (vL : ℤ) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBoundE pkg cE) (hPr : PackagePresentationsE pkg)
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hK1 : KummerCorankOneGlue)
    (hMW : MordellWeilNumberFieldPrint) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (h1 : AnalyticRank (Etw ℓ (F.h x)) 1)
    (h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0)
    (pt : CentralPointData (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))
      (hdiv_of_support (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))
        (genuineKummerDataAt_support (K := QuadraticField W.toRCData.kfin) ℓ (F.h x) 1 hℓ.1
          (fam_h_ne_zero hF.1 x) one_ne_zero))
      (W.toRCData.jrc (F.h x) W.toRCData.kfin) vL) :
    v2 (central (calUK (calZ pkg B hc vL cE hN hT hPr Pr hK1 hMW hℓ hF x h1 h0 pt))) =
      (((W.toRCData.jrc (F.h x) W.toRCData.kfin + vL +
          ((padicValInt 2 (aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)) -
            2 * chiSign ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
              ((pkg.fam Co Ce F hF).Ψ.r_prime (cE + 1)) (F.h x)) : ℕ) : ℤ)) +
        (W.toRCData.jrc (F.h x) W.toRCData.kfin + vL +
          ((padicValInt 2 (aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)) -
            2 * chiSign ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
              ((pkg.fam Co Ce F hF).Ψ.r_prime (cE + 1)) (F.h x)) : ℕ) : ℤ)) +
        (diskContribution 1 ((padicValNat 2 (Nat.card (AddCommGroup.torsion
            ((qtwist (Ecurve ℓ) (F.h x : ℚ)).baseChange
              (QuadraticField W.toRCData.kfin)).toAffine.Point)) : ℕ) : ℤ) +
          diskContribution 2 ((padicValNat 2 (calShaA ℓ (F.h x) W.toRCData.kfin) : ℕ) : ℤ) +
          diskContribution 3 ((padicValNat 2 (Nat.card (AddCommGroup.torsion
            ((qtwist (Ecurve ℓ) (F.h x : ℚ)).baseChange
              (QuadraticField W.toRCData.kfin)).toAffine.Point)) : ℕ) : ℤ)) : ℤ) :
        WithTop ℤ) := by
  classical
  have hx0 : F.h x ≠ 0 := fam_h_ne_zero hF.1 x
  have hfin := hfinite_of_genuine B (addrG W hℓ.1 x hx0)
  have hdual := bookDuality (addrG W hℓ.1 x hx0) hfin B
    (Wiring.isTotallyComplex_of_quadData_neg hc.neg (canonicalQuad hc.neg))
    (h2_of_genuine (addrG W hℓ.1 x hx0))
  have hm := m_ne_zero_of_nd (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE (cE + 1)
    (by omega) (hPr Co Ce F hF (cE + 1)).some (hT Co Ce F hF (cE + 1))).2.2.1
  let KP : KummerPointInputs B (QuadraticField W.toRCData.kfin) (Ecurve ℓ) (F.h x) calDK
      (calZK (calZ pkg B hc vL cE hN hT hPr Pr hK1 hMW hℓ hF x h1 h0 pt))
      (calWK (calZ pkg B hc vL cE hN hT hPr Pr hK1 hMW hℓ hF x h1 h0 pt))
      (W.toRCData.jrc (F.h x) W.toRCData.kfin) vL
      (aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)) -
        2 * chiSign ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
          ((pkg.fam Co Ce F hF).Ψ.r_prime (cE + 1)) (F.h x))
      (Nat.card (AddCommGroup.torsion ((qtwist (Ecurve ℓ) (F.h x : ℚ)).baseChange
        (QuadraticField W.toRCData.kfin)).toAffine.Point))
      (calShaA ℓ (F.h x) W.toRCData.kfin) :=
    { G := addrG W hℓ.1 x hx0
      hfinite := hfin
      H := calShape B hc Pr hK1 hMW hℓ hF x h1 h0
      h2 := h2_of_genuine (addrG W hℓ.1 x hx0)
      hK := Wiring.isTotallyComplex_of_quadData_neg hc.neg (canonicalQuad hc.neg)
      finite2 := finite_central_torsion hMW (addrG W hℓ.1 x hx0)
      rank_one := (calShape B hc Pr hK1 hMW hℓ hF x h1 h0).rank_one
      hdiv := hdiv_of_support (addrG W hℓ.1 x hx0)
        (genuineKummerDataAt_support (K := QuadraticField W.toRCData.kfin) ℓ (F.h x) 1 hℓ.1
          hx0 one_ne_zero)
      pt := pt
      hm := hm
      link := link_of_tie (calTieAt (pkg := pkg) (B := B) (hc := hc) (hN := hN) (hT := hT)
        (hPr := hPr) (hℓ := hℓ) (Pr := Pr) (hK1 := hK1) (hMW := hMW) hF x h1 h0
        (calIA hc hℓ hF x) pt) (calHKc _)
      arith := diskArith_of_pinned hc.neg _ _ _ rfl (calTw hℓ hF x)
        (ZInQ.Contrib.OneProof.Ms7Mx.CalB.HD.selDualityPrint_of_bookProps B _)
        (calSel Pr hMW B.milneLocalFiniteness B.milneGlobalFiniteness
          B.milneLocalDimensionTwo B.milneGlobalDimensionTwo hc hℓ hF x h1 h0 hfin hdual
          (fun i => by
            rw [ZInQ.Contrib.OneProof.Ms7Mx.CalB.HD.card_selH_reflect _ hfin hdual
              (fun i _ =>
                ZInQ.Contrib.RC53Assist.CalibrationShape.canonicalCentralReductionMap_quasiIso
                  _ i) i 1]
            norm_num))
        (calMWr Pr hMW hc hℓ hF x h1 h0) }
  exact (KP.toBlockZ.toR hm).leafHK B hm (calHKc _) calHadj

/-- **`CentralSpecValAt` at `cal`'s data** (`z_K = calZK (calZ … pt)`, `w_K = calWK (calZ … pt)`,
`D_W = calDWA …`) at every `t`-expansion of a slot coordinate `uP`, from `SlotPrimValAt uP` at the
frozen integers (FR's chain: `Ms6AddressInputsNB.toUTC`, `CalibrationModelHC.nonempty_modelP`).
PROVED. -/
theorem cal_centralSpecValAt (pkg : GenuineSelmerPackageE W) (B : CalibrationBookProps)
    (q28 : ZInQ.Contrib.OneProof.Ms7E24.MilneADT_I_2_8_p26)
    (hc : CompanionFacts W.toRCData) (vL : ℤ) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBoundE pkg cE) (hPr : PackagePresentationsE pkg)
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hS0 : S0 ℓ ⊆ W.toRCData.S)
    (hIn : TateInertiaTrivialPrint)
    (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hK1 : KummerCorankOneGlue)
    (hMW : MordellWeilNumberFieldPrint) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (h1 : AnalyticRank (Etw ℓ (F.h x)) 1)
    (h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0)
    (hmov : 2 ≤ (placesOf (QuadraticField W.toRCData.kfin)
      ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ)).ncard)
    (pt : CentralPointData (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))
      (hdiv_of_support (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))
        (genuineKummerDataAt_support (K := QuadraticField W.toRCData.kfin) ℓ (F.h x) 1 hℓ.1
          (fam_h_ne_zero hF.1 x) one_ne_zero))
      (W.toRCData.jrc (F.h x) W.toRCData.kfin) vL)
    (uP : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda)
    (hS : SlotPrimValAt uP (W.toRCData.jrc (F.h x) W.toRCData.kfin) vL
      ((padicValInt 2 (aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)) -
        2 * chiSign ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
          ((pkg.fam Co Ce F hF).Ψ.r_prime (cE + 1)) (F.h x)) : ℕ) : ℤ)
      ((padicValNat 2 (Nat.card (AddCommGroup.torsion ((qtwist (Ecurve ℓ) (F.h x : ℚ)).baseChange
        (QuadraticField W.toRCData.kfin)).toAffine.Point)) : ℕ) : ℤ)
      ((padicValNat 2 (calShaA ℓ (F.h x) W.toRCData.kfin) : ℕ) : ℤ)
      ((padicValInt 2 ((((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℕ) : ℤ) + 1 -
        chiSign ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)) ((pkg.fam Co Ce F hF).Ψ.r_prime (cE + 1))
          (F.h x) * aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))) : ℕ) : ℤ)
      ((omega (F.h x) : ℕ) : ℤ)) :
    ∀ u : PowerSeries ℚ_[2], IsTExpansion uP u →
      CentralSpecValAt (calZK (calZ pkg B hc vL cE hN hT hPr Pr hK1 hMW hℓ hF x h1 h0 pt))
        (calWK (calZ pkg B hc vL cE hN hT hPr Pr hK1 hMW hℓ hF x h1 h0 pt))
        (calDWA pkg hc cE hF x hmov) u :=
  centralSpecValAt_of_slotPrimVal uP _ _ _ _ _ _ _ _ _ _ _ _ _ hS
    (cal_lengthGap pkg B q28 hc cE hN hT hPr hℓ hS0 hIn hF x hmov)
    (cal_kummerValuation pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0 pt)
    (central_calZK_mul_calWK _)

end Cal

end ZInQ.Contrib.OneProof.Ms7Mx.CalB.HPc
