import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.ChainViewModelS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.StagesVS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HkappaSlot
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.KappaZero
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.StagesOn

/-!
# The chain-view base-zero model from slot-model data (generic transport)

Manuscript `diophantine_zq.tex`, the base-zero model (tex 4330–4376, 3895–3968) at a chain view: as the
no-chain `viewModelOfCone`, from the slot-model data of stage matrices `c` whose blocks `d₀, d₁, d₂` are
the view's and whose start classes are the view's up to the multiplier `L_f` (mod the `2`-adic stage
ideals). Generic: no headline data.

* `rankCast` (PROVED): the slot-model data move along a rank cast of the stage matrices;
* `chainViewModel_of_data` (definition): the `BaseZeroChainViewModel` (stages by `exists_stagesV`,
  the central side by `slotKummer_of_cone` at the view's base complex).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

open Matrix Filter Module
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.CalPoint ZInQ.Manuscript.RC.BaseZeroLimit
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion KS)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.OneProof.GenuineSelmerB (kummerK0)
open ZInQ.Contrib.OneProof.MsHeegnerStages (PackageStages45 stageD0)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (ChainView)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre (ConeHEquiv lin mlim)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ (CK kx kappa_boundary_of_zero slotKummer_of_cone ConeHEquiv.congrY ConeHEquiv.congrY_qd)
open ZInQ.Contrib.OneProof.Ms3StageMaps (kummerModel kummerModelHom KummerPerfect)
open scoped Classical

variable {ℓ : ℕ} [hE : (Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} {S : Set (IsDedekindDomain.HeightOneSpectrum
    (NumberField.RingOfIntegers C.K))} {hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n)}
  (hP : KummerPerfect S (curveOver ℓ C.K) hFull) {P : (curveOver ℓ C.K).toAffine.Point}

/-- **Slot-model data move along a rank cast of the stage matrices.** PROVED. -/
theorem rankCast {m0 m1 m2 m0' m1' m2' : ℕ} (hm : (m0', m1', m2') = (m0, m1, m2))
    {c : ℕ → ChainMat LamI m0 m1 m2} {c' : ℕ → ChainMat LamI m0' m1' m2'} (hc : HEq c' c)
    {Q : Type} [Fintype Q] [DecidableEq Q] {κ : Fin (kummerModel hP).m0 ⊕ Unit ⊕ Fin (kummerModel hP).m1 → ℤ_[2]}
    (h : ∃ (Dc : ConeHEquiv ℤ_[2] Q (kummerModel hP).d0 (kummerModel hP).d1 (kummerModel hP).d2
        (mlim U hU (fun s => ((c' s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
        (mlim U hU (fun s => ((c' s).d1.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
        (mlim U hU (fun s => ((c' s).d2.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s))))
      (_ : LinearMap.ker (lin Dc.qd) = ⊥) (st : PackageStages45 c' U P) (b₀ : Fin m0' → ℤ_[2]),
      Limits.ulimVec U st.jay = Dc.f1 *ᵥ κ + mlim U hU (fun s =>
        ((c' s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)) *ᵥ b₀) :
    ∃ (Dc : ConeHEquiv ℤ_[2] Q (kummerModel hP).d0 (kummerModel hP).d1 (kummerModel hP).d2
        (mlim U hU (fun s => ((c s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
        (mlim U hU (fun s => ((c s).d1.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
        (mlim U hU (fun s => ((c s).d2.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s))))
      (_ : LinearMap.ker (lin Dc.qd) = ⊥) (st : PackageStages45 c U P) (b₀ : Fin m0 → ℤ_[2]),
      Limits.ulimVec U st.jay = Dc.f1 *ᵥ κ + mlim U hU (fun s =>
        ((c s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)) *ᵥ b₀ := by
  simp only [Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl, rfl⟩ := hm
  obtain rfl := eq_of_heq hc
  exact h

/-- **The chain-view model from slot-model data over matching stage matrices** (`V`'s blocks are
`c`'s, `V`'s start classes are `L_f · c`'s mod `twoAdicStage`; stages via `exists_stagesV`). Definition. -/
def chainViewModel_of_data {V : ChainView C D F 0 U hU} (c : ℕ → ChainMat LamI V.m0 V.m1 V.m2)
    (hd : ∀ s, (V.model s).d0 = (c s).d0 ∧ (V.model s).d1 = (c s).d1 ∧ (V.model s).d2 = (c s).d2)
    {Lf : ℤ} (hLf : Lf ≠ 0) (hz : ∀ s a, PowerSeries.constantCoeff ((V.model s).zP0 a) -
      (Lf : ℤ_[2]) * PowerSeries.constantCoeff ((c s).zP0 a) ∈ twoAdicStage s)
    (hdiv : GlobalDivisionTowers S (curveOver ℓ C.K)) (heegner : HeegnerDataSqrt (Ecurve ℓ) ‹_› (D.kfin : ℚ) C.K P)
    {Rt : ℕ → ((curveOver ℓ C.K).baseChange (KS C.K S)).toAffine.Point} (hR : IsGlobalDivTower (curveOver ℓ C.K) P Rt)
    (h0 : finrank ℚ_[2] ((kummerK0 hE C.K S hFull).homology 0) = 0)
    (h1 : finrank ℚ_[2] ((kummerK0 hE C.K S hFull).homology 1) = 1)
    (h2 : finrank ℚ_[2] ((kummerK0 hE C.K S hFull).homology 2) = 1)
    (h3 : finrank ℚ_[2] ((kummerK0 hE C.K S hFull).homology 3) = 0)
    (κ : Fin (kummerModel hP).m0 ⊕ Unit ⊕ Fin (kummerModel hP).m1 → ℤ_[2]) (hκ : (kummerModel hP).d1 *ᵥ κ = 0)
    (b : (CK S (curveOver ℓ C.K) hFull).X 0)
    (hb : ((CK S (curveOver ℓ C.K) hFull).d 0 1).hom b = ((GHom.toCC (kummerModelHom hP)).f 1).hom κ - kx hR)
    (h : ∃ (Dc : ConeHEquiv ℤ_[2] (Fin 2 ⊕ Fin 2) (kummerModel hP).d0 (kummerModel hP).d1 (kummerModel hP).d2
        (mlim U hU (fun s => ((c s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
        (mlim U hU (fun s => ((c s).d1.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
        (mlim U hU (fun s => ((c s).d2.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s))))
      (_ : LinearMap.ker (lin Dc.qd) = ⊥) (st : PackageStages45 c U P) (b₀ : Fin V.m0 → ℤ_[2]),
      Limits.ulimVec U st.jay = Dc.f1 *ᵥ κ + mlim U hU (fun s =>
        ((c s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)) *ᵥ b₀) :
    BaseZeroChainViewModel C V :=
  have hst := exists_stagesV c V.model Lf hLf (Eventually.of_forall fun i => by
    simp only [stageD0, (hd i).1]) (Eventually.of_forall fun i a => hz i a) h.choose_spec.2.choose
  have hf : ∀ {b0 b1 b2} (e0 : _ = b0) (e1 : _ = b1) (e2 : _ = b2),
      (ConeHEquiv.congrY e0 e1 e2 h.choose).f1 = h.choose.f1 := by intro _ _ _ e0 e1 e2; subst e0 e1 e2; rfl
  have hK := slotKummer_of_cone hE hP hdiv hR V.model hU V.f V.ps.length V.hs
    (ConeHEquiv.congrY (by simp only [(hd _).1]) (by simp only [(hd _).2.1]) (by simp only [(hd _).2.2])
      h.choose) (by rw [ConeHEquiv.congrY_qd]; exact h.choose_spec.1) h0 h1 h2 h3 κ hκ b hb
    (fun h0' => kappa_boundary_of_zero hP hdiv hR h0' κ hκ b hb) _ h.choose_spec.2.choose_spec.choose
    (by rw [hst.choose_spec.2.2.1]; refine h.choose_spec.2.choose_spec.choose_spec.trans ?_
        rw [hf]; simp only [(hd _).1])
  { P := P, heegner := heegner, S := S, hFull := hFull, hdiv := hdiv, central := hK.1
    iota := hK.2.choose, hcyc := hK.2.choose_spec.1, hiota := hK.2.choose_spec.2.1
    stages := hst.choose, hkappa := hK.2.choose_spec.2.2 }

end ZInQ.Contrib.OneProof.Ms7Mx.S8
