import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HkappaIota
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.KappaClass
import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.BaseZero

/-!
# Rank 10: the Kummer fields of the base-zero slot from a cone package

For an integral cone package `D` from the Kummer model onto the `U`-limit of the stage reductions
of a chain `c` (with disk condition `hq`), the Kummer dimensions `h0 … h3`, a point `P` with a
global division tower, its model Kummer cycle `κ` (`exists_kappa`), and a central vector `J` with
`J = D.f₁ κ + (limit d⁰) b₀`, **`slotKummer_of_cone`** gives the slot fields `central`, and an
`iota` with `hcyc`, `hiota` and the Kummer relation
`toQ J = iota (ratKummer P) + (central d⁰) w`.

The zero case `ratKummer P = 0` takes `κ` to be a rational boundary (`hzero`); its `iota` comes from
a model cycle that is not a rational boundary (`exists_nonboundary`, `kummerModel_ranks`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open Matrix Module Filter
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.CalPoint
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)
open ZInQ.Contrib.OneProof.GenuineSelmerB (kummerK0 kummerH1Q ratKummer fourMap baseCx
  CentralKummerDims)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion KS)
open ZInQ.Contrib.OneProof.Ms3StageMaps (kummerModel kummerModelHom KummerPerfect)

variable {ℓ : ℕ} (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic) {K : Type} [Field K]
  [NumberField K] [DecidableEq K] {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))}
  {hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n)}

/-- **The Kummer fields of the base-zero slot from a cone package.** Kind: PROVED. -/
theorem slotKummer_of_cone (hP : KummerPerfect S (curveOver ℓ K) hFull)
    (hdiv : GlobalDivisionTowers S (curveOver ℓ K)) {P : (curveOver ℓ K).toAffine.Point}
    {Rt : ℕ → ((curveOver ℓ K).baseChange (KS K S)).toAffine.Point}
    (hR : IsGlobalDivTower (curveOver ℓ K) P Rt)
    {m0 m1 m2 : ℕ} (c : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (f : FrobSeq LamI) (n : ℕ)
    (hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (Limits.stageIdeal s) f n)
    {Q : Type} [Fintype Q] [DecidableEq Q]
    (D : ConeHEquiv ℤ_[2] Q (kummerModel hP).d0 (kummerModel hP).d1 (kummerModel hP).d2
      (mlim U hU (fun s => ((c s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((c s).d1.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
      (mlim U hU (fun s => ((c s).d2.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s))))
    (hq : LinearMap.ker (lin D.qd) = ⊥)
    (h0 : finrank ℚ_[2] ((kummerK0 hE K S hFull).homology 0) = 0)
    (h1 : finrank ℚ_[2] ((kummerK0 hE K S hFull).homology 1) = 1)
    (h2 : finrank ℚ_[2] ((kummerK0 hE K S hFull).homology 2) = 1)
    (h3 : finrank ℚ_[2] ((kummerK0 hE K S hFull).homology 3) = 0)
    (κ : Fin (kummerModel hP).m0 ⊕ Unit ⊕ Fin (kummerModel hP).m1 → ℤ_[2])
    (hκ : (kummerModel hP).d1 *ᵥ κ = 0)
    (b : (CK S (curveOver ℓ K) hFull).X 0)
    (hb : ((CK S (curveOver ℓ K) hFull).d 0 1).hom b =
        ((GHom.toCC (kummerModelHom hP)).f 1).hom κ - kx hR)
    (hzero : ratKummer hE K S hFull hdiv P = 0 → ∃ u, vq κ = mq (kummerModel hP).d0 *ᵥ u)
    (J : cD1 m0 m1 0 → ℤ_[2]) (b₀ : Fin m0 → ℤ_[2])
    (hJ : J = D.f1 *ᵥ κ +
      mlim U hU (fun s => ((c s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)) *ᵥ
        b₀) :
    CentralKummerDims (fourMap Rings.rhoT (baseCx c hU f n hs)) (kummerK0 hE K S hFull) ∧
      ∃ iota : kummerH1Q hE K S hFull →ₗ[ℚ_[2]] (cD1 m0 m1 0 → ℚ_[2]),
        (∀ x, (fourMap Rings.rhoT (baseCx c hU f n hs)).d1 *ᵥ iota x = 0) ∧
        (∀ x, (∃ w, iota x = (fourMap Rings.rhoT (baseCx c hU f n hs)).d0 *ᵥ w) → x = 0) ∧
        ∃ w, ZInQ.Contrib.OneProof.MsHeegnerStages.toQ J =
          iota (ratKummer hE K S hFull hdiv P) +
            (fourMap Rings.rhoT (baseCx c hU f n hs)).d0 *ᵥ w := by
  have hC0 : (fourMap Rings.rhoT (baseCx c hU f n hs)).d0 =
      mq (mlim U hU (fun s => ((c s).d0.map PowerSeries.constantCoeff).map
        (PadicInt.toZModPow s))) := by
    rw [ZInQ.Contrib.CentralQ.centralD0_eq, ZInQ.Contrib.CentralQ.mlim_reduce_eq]
  have hC1 : (fourMap Rings.rhoT (baseCx c hU f n hs)).d1 =
      mq (mlim U hU (fun s => ((c s).d1.map PowerSeries.constantCoeff).map
        (PadicInt.toZModPow s))) := by
    rw [ZInQ.Contrib.OneProof.Ms2CentralFibre.centralD1_eq,
      ZInQ.Contrib.CentralQ.mlim_reduce_eq]
  have : FiniteDimensional ℚ_[2] (kummerH1Q hE K S hFull) :=
    ZInQ.Contrib.CentralQ.finiteDimensional_rationalKummer hP 1
  refine ⟨ZInQ.Contrib.CentralQ.central_of_kummerPerfect hP c hU f n hs D hq h0 h1 h2 h3, ?_⟩
  by_cases hv : ratKummer hE K S hFull hdiv P = 0
  · obtain ⟨κ', hκ', hnb'⟩ := exists_nonboundary _ _ (ZInQ.Contrib.CentralQ.kummerModel_ranks hP).2.1
    have : Nontrivial (kummerH1Q hE K S hFull) := Module.nontrivial_of_finrank_eq_succ h1
    obtain ⟨v, hv'⟩ := exists_ne (0 : kummerH1Q hE K S hFull)
    obtain ⟨φ, hc, hi, -⟩ := exists_iota_hkappa D hq h1 v hv' κ' hκ' hnb' (D.f1 *ᵥ κ') 0
      (by rw [Matrix.mulVec_zero, add_zero]) _ hC0 _ hC1
    obtain ⟨u, hu⟩ := hzero hv
    obtain ⟨w, hw⟩ := hkappa_of_cone D φ 0 κ (-u)
      (by rw [map_zero, hu, Matrix.mulVec_neg, add_neg_cancel]) J b₀ hJ _ hC0
    exact ⟨iotaCone D φ, hc, hi, w, by rw [hv]; exact hw⟩
  · have hnb := kappa_not_boundary hP hdiv hR hv κ b hb
    obtain ⟨φ, hc, hi, hk⟩ := exists_iota_hkappa D hq h1 _ hv κ hκ hnb J b₀ hJ _ hC0 _ hC1
    exact ⟨iotaCone D φ, hc, hi, hk⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
