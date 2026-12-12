import ZInQKernel.Contrib.LocalCoh.R5Main
import ZInQKernel.Contrib.LocalCoh.R5V

/-!
# R4 + R5: `Disk.UnramifiedQuotientPrint` (lane C)

**`unramifiedQuotientPrint_of_dict`** (PROVED): main's exact `UnramifiedQuotientPrint W i α v s hs
hs0 hFull hα` (`cal`'s `hU` / `hU′` at one `i`), from

* the counted prints `DerivedKummer.MilneFiniteLocalDualityPrint` (`B.milneFiniteLocalDuality`),
  `DerivedKummer.MilneLocalDualityPrint` (`B.milneLocalDuality` through main's proved
  LevelwiseSign bridge) and `Ms7E24.MilneADT_I_2_8_p26` (`q28`);
* lane c-B's producers: the dictionary `D : TwistDictHyp W i α v h`, its Kummer form `hκ`
  (`twistDictHyp_of_locallyQuad_kummerIota`) and `hUr` (inertia acts trivially on `M_i`).

H²: R4 (`nonempty_locH2_equiv_quot`). H¹: the genuine Kummer condition is `A_i ⊗ κ(E^{(h)}(K_v))` in
coordinates (`mem_iff_of_span`, `h1ChainG_actualKummerMap`), `H¹/κ ≃ ker(σ − q)` at the curve
(`nonempty_quotKummer_equiv_kerSubQ_of_goodReductionV`), and the generic assembly
`exists_quot_equiv_ker`. p38-free.
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

open CategoryTheory NumberField IsDedekindDomain TensorProduct TauCeti TauCeti.ContCohomology
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (frobMinus)

section R5Final

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) [W.IsElliptic] (i : ℕ) (α : GKS K S →* (Acoef i)ˣ) [IsOpenKer α]
  (v : Places K S) (s : KS K S) {h : K} (hs : s ^ 2 = algebraMap K (KS K S) h) (hs0 : s ≠ 0)
  (hFull : FullTorsion K S W (2 ^ i)) (hα : IsLocallyQuadAt i α (quadChar s hs hs0) v.1)

open scoped Classical in
/-- **R4 + R5: the unramified local computation** (`hU` / `hU′` at one `i`). PROVED. -/
theorem unramifiedQuotientPrint_of_dict
    (hPf : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneFiniteLocalDualityPrint)
    (hPL : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneLocalDualityPrint)
    (q28 : ZInQ.Contrib.OneProof.Ms7E24.MilneADT_I_2_8_p26)
    (D : TwistDictHyp W i α v h)
    (hκ : ∀ t, D.e (kummerIotaBase W i s hs hs0 α hFull v.1 t) =
      (1 : Acoef i) ⊗ₜ (compSepTors (v.1.adicCompletion K) (localTwist W h v.1) (2 ^ i)).symm t)
    (hUr : ∀ g : Gloc K v.1, urRes K v.1 g = 1 →
      ∀ x : Mcoef K S W i α, locMap K S v.1 g • x = x) :
    ZInQ.Contrib.OneProof.Ms2Calibration.Disk.UnramifiedQuotientPrint W i α v s hs hs0 hFull hα := by
  intro σ q h2 hgood hq hσ
  refine ⟨?_, nonempty_locH2_equiv_quot W i α v hPf D (ne_zero_of_sqrt s hs hs0) hUr h2 σ q hq hσ⟩
  have := isElliptic_localTwist W (ne_zero_of_sqrt s hs hs0) v.1
  have hlift : IsArithFrobeniusLift (v.1.adicCompletion K) σ :=
    isArithFrobeniusLift_of_isArithFrobenius v.1 (by rw [hq]; exact hσ)
  have hqres : Nat.card
      (IsLocalRing.ResidueField ↥(ValuativeRel.valuation (v.1.adicCompletion K)).integer) = q := by
    rw [← hq]; exact ZInQ.Manuscript.RC.Local.natCard_residueField_adicCompletion K v.1
  obtain ⟨c⟩ := nonempty_quotKummer_equiv_kerSubQ_of_goodReductionV v.1 hPf hPL q28 h2
    (localTwist W h v.1) hgood i hlift
  rw [hqres] at c
  exact exists_quot_equiv_ker (F := v.1.adicCompletion K) i (nsmul_torsionBy_eq_zero (2 ^ i))
    (dictLoc W i α v D) (dict_he W i α v D) (locH1AddEquiv W i α v)
    (locH1AddEquiv_smul W i α v)
    (ZInQ.Contrib.RC53Assist.Calibration.kummerImageH1 W i α v s hs hs0 hFull hα) _
    (mem_iff_of_span (F := v.1.adicCompletion K) i (nsmul_torsionBy_eq_zero (2 ^ i))
      (dictLoc W i α v D) (dict_he W i α v D) (locH1AddEquiv W i α v)
      (locH1AddEquiv_smul W i α v)
      ((localTwist W h v.1).kummerMap (2 ^ i)
        (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero))))
      (actualKummerMap W i s hs hs0 α hFull v hα) _
      (ZInQ.Contrib.RC53Assist.Calibration.kummerImageH1_eq_span W i α v s hs hs0 hFull hα)
      (h1ChainG_actualKummerMap W i α v s hs hs0 hFull hα D hκ))
    _ (frobMinus W i α v σ q) (dict_frobMinus W i α v D σ q) c

end R5Final

end ZInQ.Contrib.LocalCoh
