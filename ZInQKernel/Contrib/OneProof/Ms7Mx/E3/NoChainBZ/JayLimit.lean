import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.StagesF1
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.StageRel
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HkappaStage

/-!
# Rank 10: the limit relation of the Kummer coordinates (no-chain package)

At every retained stage, let the stage cone map factor through the Kummer comparison with stage
part `T_s`, and let `jay s` lift the reduction of the stage Kummer cycle `T_s(1 ⊗ x)`. Then the
`U`-limit of `jay` is `D.f₁ κ` plus a `Y`-boundary of the limit package, for the model Kummer cycle
`κ` of `x`: `ulimVec_jay_eq`. This is the input `hJ` of `exists_iota_hkappa`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open CategoryTheory Matrix Filter
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom bcBlock Rz)
open ZInQ.Contrib.OneProof.Ms3StageInverse (rzEquivZMod)
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.CoefModules (FullTorsion KS)
open ZInQ.Manuscript.RC.CalPoint

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
  {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))}
  {W : WeierstrassCurve K} [W.IsElliptic] {hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)}
  (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect S W hFull)

/-- Reduction of a stage vector over `ℤ₂/2^s` commutes with a matrix map. -/
theorem rz_mulVec {m n : Type} [Fintype n] (s : ℕ) (A : Matrix m n (Rz s)) (v : n → Rz s) :
    (fun i => rzEquivZMod s ((A *ᵥ v) i)) =
      A.map (rzEquivZMod s).toRingHom *ᵥ fun j => rzEquivZMod s (v j) := by
  funext i
  exact RingHom.map_mulVec (rzEquivZMod s).toRingHom A v i

/-- **The limit relation of the Kummer coordinates.** -/
theorem ulimVec_jay_eq (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    {m0 m1 m2 : ℕ} (c : ℕ → ChainMat LamI m0 m1 m2) {Gs : Set ℕ} (hG : Gs ∈ U)
    {Xs : ∀ s, GCx (StageRing s)} (st : ∀ s, s ∈ Gs → CMState m0 m1 m2 (Xs s) 0)
    (hc : ∀ s (h : s ∈ Gs), c s = stageLift s (ZInQ.Contrib.OneProof.Ms7E9.st0Mat (st s h)))
    {Q : Type} [Fintype Q] [DecidableEq Q]
    (P : ∀ s (h : s ∈ Gs), ConeHEquiv (Rz s) Q
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d0
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d1
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d2
      (fibBlock (st s h)).d0 (fibBlock (st s h)).d1 (fibBlock (st s h)).d2)
    (f : ∀ s (h : s ∈ Gs), GHom (bcBlock (algebraMap ℤ_[2] (Rz s))
      (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).toGCx (fibBlock (st s h)).toGCx)
    (hPf : ∀ s h, (P s h).f1 = fM1 (f s h))
    (T : ∀ s (h : s ∈ Gs), (bcCx (Rz s) (selCx
      (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData S W hFull))).toCC ⟶
        (fibBlock (st s h)).toGCx.toCC)
    (hf : ∀ s h, GHom.toCC (f s h) =
      GHom.toCC (blockG s (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)) ≫
        GHom.toCC (bcHom (Rz s) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)) ≫ T s h)
    {Pt : W.toAffine.Point} {Rt : ℕ → (W.baseChange (KS K S)).toAffine.Point}
    (hR : IsGlobalDivTower W Pt Rt)
    (κ : Fin (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).m0 ⊕ Unit ⊕
      Fin (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).m1 → ℤ_[2])
    (b : (CK S W hFull).X 0)
    (hb : ((CK S W hFull).d 0 1).hom b =
        ((GHom.toCC (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)).f 1).hom κ - kx hR)
    (jay : ℕ → Fin m0 ⊕ Unit ⊕ Fin m1 → ℤ_[2])
    (hjay : ∀ s (h : s ∈ Gs) i, PadicInt.toZModPow s (jay s i) =
      rzEquivZMod s (degVec1 (T s h) (oneT1 s (kx hR)) i)) :
    ∃ w, ZInQ.Manuscript.RC.Limits.ulimVec U jay =
      (noChainD U hU _ c hG st hc P).f1 *ᵥ κ +
        mlim U hU (fun s => ((c s).d0.map PowerSeries.constantCoeff).map
          (PadicInt.toZModPow s)) *ᵥ w := by
  classical
  obtain ⟨hD, hDs⟩ := noChainD_f1 U hU _ c hG st hc P
  let bs : ∀ s, Fin m0 → ZMod (2 ^ s) := fun s =>
    if h : s ∈ Gs then -fun j => rzEquivZMod s (degVec0 (T s h) (oneT0 s b) j)
    else 0
  refine ⟨fun j => ulimZ U hU fun s => bs s j, ?_⟩
  rw [hD]
  apply ulimVec_eq_of_stages U hU
  filter_upwards [hG] with s hs i
  have hrel := fk1_of_factor hP s (f s hs) (T s hs) (hf s hs) hR κ b hb
  rw [hjay s hs i, hDs s hs, hPf s hs]
  have hbs : bs s = -fun j => rzEquivZMod s (degVec0 (T s hs) (oneT0 s b) j) :=
    dite_eq_left_of_eq_true (eq_true hs)
  rw [hbs, ← fibBlock_d0_zmod (st s hs) (c s) (hc s hs)]
  have hfm : fM1 (f s hs) *ᵥ redVec s κ = fk (f s hs) 1 (redVec s κ) :=
    LinearMap.toMatrix'_mulVec _ _
  have key : (fun i => rzEquivZMod s (degVec1 (T s hs) (oneT1 s (kx hR)) i)) =
      (fM1 (f s hs)).map (rzEquivZMod s).toRingHom *ᵥ (fun j => rzEquivZMod s (redVec s κ j)) +
        (fibBlock (st s hs)).d0.map (rzEquivZMod s).toRingHom *ᵥ
          -fun j => rzEquivZMod s (degVec0 (T s hs) (oneT0 s b) j) := by
    rw [← rz_mulVec, Matrix.mulVec_neg, ← rz_mulVec, hfm, hrel]
    funext j
    simp only [Pi.add_apply, Pi.neg_apply, map_add]
    abel
  exact congrFun key i

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
