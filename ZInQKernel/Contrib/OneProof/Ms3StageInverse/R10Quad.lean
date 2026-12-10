import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.FrobeniusDet
import ZInQKernel.Contrib.RC53Assist.StagePrimes.Arithmetic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_EmptyChain_Producer
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.MovingSplit
import ZInQKernel.Contrib.CloudB3E1RingClass.CompanionField

/-!
# Two places above a prime of a quadratic field (verbatim copy for rank 10)

`mul_eq_span_of_two_places`, `frobQFixes_of_two_places` and `not_dvd_discr_coreCharKNB`: copied
verbatim from lane a2's `Ms3StageInverse.SmIotaSw` (namespace-isolated); to be replaced by an
import once that lands.
-/

open NumberField IsDedekindDomain

namespace ZInQ.Contrib.OneProof.Ms3StageInverse.R10Quad

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring

variable {K : Type} [Field K] [NumberField K]

/-- **The two places above a prime with two places multiply to `(r)`** (norms). PROVED. -/
theorem mul_eq_span_of_two_places (h2 : Module.finrank ℚ K = 2) {r : ℕ} (hr : r.Prime)
    (w w' : HeightOneSpectrum (𝓞 K)) (hw : ((r : ℤ) : 𝓞 K) ∈ w.asIdeal)
    (hw' : ((r : ℤ) : 𝓞 K) ∈ w'.asIdeal) (hne : w ≠ w') :
    w.asIdeal * w'.asIdeal = Ideal.span {((r : ℤ) : 𝓞 K)} := by
  have hw0 : ((r : ℕ) : 𝓞 K) ∈ w.asIdeal := by rw [← Int.cast_natCast]; exact hw
  have hw0' : ((r : ℕ) : 𝓞 K) ∈ w'.asIdeal := by rw [← Int.cast_natCast]; exact hw'
  have hc := ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.card_residue_of_two_places
    (le_of_eq h2) r hr w w' hw0 hw0' hne
  have hc' := ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.card_residue_of_two_places
    (le_of_eq h2) r hr w' w hw0' hw0 (Ne.symm hne)
  have hne' : w.asIdeal ≠ w'.asIdeal := fun h => hne (HeightOneSpectrum.ext h)
  have hcop := w.isMaximal.coprime_of_ne w'.isMaximal hne'
  have hinf : w.asIdeal * w'.asIdeal = w.asIdeal ⊓ w'.asIdeal := Ideal.mul_eq_inf_of_coprime hcop
  have hle : Ideal.span {((r : ℤ) : 𝓞 K)} ≤ w.asIdeal * w'.asIdeal := by
    rw [hinf, Ideal.span_singleton_le_iff_mem]
    exact ⟨hw, hw'⟩
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hnr : Ideal.absNorm (Ideal.span {((r : ℤ) : 𝓞 K)}) = r ^ 2 := by
    rw [Ideal.absNorm_span_singleton]
    have e : ((r : ℤ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (r : ℤ) := (eq_intCast (algebraMap ℤ (𝓞 K)) _).symm
    rw [e, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, h2]
    simp
  have hnw : Ideal.absNorm w.asIdeal = r := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact hc
  have hnw' : Ideal.absNorm w'.asIdeal = r := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact hc'
  have hJ1 : Ideal.absNorm J = 1 := by
    have := congrArg Ideal.absNorm hJ
    rw [map_mul, map_mul, hnr, hnw, hnw'] at this
    have hr0 : r * r ≠ 0 := Nat.mul_ne_zero hr.ne_zero hr.ne_zero
    rw [sq] at this
    exact (Nat.mul_eq_left hr0).mp this.symm
  rw [Ideal.absNorm_eq_one_iff.mp hJ1, Ideal.mul_top] at hJ
  exact hJ.symm

/-- **A prime with two places above it in a quadratic field is fixed by its Frobenius**
(decomposition): `frobQ r` acts on `K` as an automorphism; if it were the nontrivial one, `(r)`
would be prime in `𝓞 K` (`inert_of_nontrivial_rational_frobenius`), against the two places.
PROVED. -/
theorem frobQFixes_of_two_places {E : WeierstrassCurve ℚ} (C : TateCoef E)
    (h2 : Module.finrank ℚ C.K = 2) {r : ℕ} (hr : r.Prime) (hd : ¬ (r : ℤ) ∣ NumberField.discr C.K)
    (w w' : HeightOneSpectrum (𝓞 C.K)) (hw : ((r : ℤ) : 𝓞 C.K) ∈ w.asIdeal)
    (hw' : ((r : ℤ) : 𝓞 C.K) ∈ w'.asIdeal) (hne : w ≠ w') :
    FrobQFixes C r := by
  have : Algebra.IsQuadraticExtension ℚ C.K := ⟨h2⟩
  set g := frobQ r with hg
  let g' : AlgebraicClosure C.K ≃ₐ[ℚ] AlgebraicClosure C.K := (C.e.trans g).trans C.e.symm
  let κ : C.K ≃ₐ[ℚ] C.K := g'.restrictNormal C.K
  have hκ : ∀ x : C.K, g (C.e (algebraMap C.K (AlgebraicClosure C.K) x)) =
      C.e (algebraMap C.K (AlgebraicClosure C.K) (κ x)) := by
    intro x
    rw [AlgEquiv.restrictNormal_commutes g' C.K x]
    simp [g']
  intro x
  by_cases hid : κ.toRingEquiv = RingEquiv.refl C.K
  · have : κ x = x := by
      have := congrArg (fun f : C.K ≃+* C.K => f x) hid
      simpa using this
    rw [hκ x, this]
  · exfalso
    obtain ⟨hP, -⟩ := ZInQ.Contrib.RC53Assist.StagePrimes.inert_of_nontrivial_rational_frobenius h2
      C.e κ.toRingEquiv hid g r hr (isFrobAtC10_frobQ hr) hκ hd
    have hw0 : ((r : ℕ) : 𝓞 C.K) ∈ w.asIdeal := by rw [← Int.cast_natCast]; exact hw
    have hw0' : ((r : ℕ) : 𝓞 C.K) ∈ w'.asIdeal := by rw [← Int.cast_natCast]; exact hw'
    have hne0 : Ideal.span {((r : ℕ) : 𝓞 C.K)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact_mod_cast hr.ne_zero
    have hM := hP.isMaximal hne0
    have e1 : Ideal.span {((r : ℕ) : 𝓞 C.K)} = w.asIdeal :=
      hM.eq_of_le w.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hw0)
    have e2 : Ideal.span {((r : ℕ) : 𝓞 C.K)} = w'.asIdeal :=
      hM.eq_of_le w'.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hw0')
    exact hne (HeightOneSpectrum.ext (e1.symm.trans e2))

open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.OneProof.Ms7Mx.E9
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.GenuineSelmerW (sqrtQbar sqrtQbar_sq)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (idxDataK coreCoefK coreCharKNB)
open ZInQ.Contrib.OneProof.Ms4Final (CharOverNB)

/-- **The moving primes of the headline's core character do not divide `disc K`** (as in main's
`movingPrimesSplit_coreCharKNB`: the good prime avoids the discriminant's primes). PROVED. -/
theorem not_dvd_discr_coreCharKNB {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {ℓ : ℕ} {h : ℤ}
    {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {F : Family}
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (hc : CharOverNB serre cmj hℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (i : ℕ) :
    ¬ (((coreCharKNB hc).r i : ℕ) : ℤ) ∣ NumberField.discr (coreCoefK D₀ kSel ℓ h hℓ.1).K := by
  obtain ⟨hk0, hksq, -, -, -, hk4, -⟩ := hcf
  have hIO := (Classical.choose_spec hc).2 i
  have hst : ((coreCharKNB hc).I i).sqrtD ^ 2 =
      sqrtQbar (idxDataK D₀ kSel ℓ h).toRCData.kfin ^ 2 := by
    rw [((coreCharKNB hc).I i).sqrtD_sq, sqrtQbar_sq, hIO.1]
  have hg' := goodPrime_of_sq_eq ((coreCharKNB hc).r_good i) hst
  have hdisc := ZInQ.Contrib.CloudB3E1RingClass.discr_quadField
    (sqrtQbar_sq (idxDataK D₀ kSel ℓ h).toRCData.kfin) hk0 hksq hk4
  intro hr
  exact hg'.2.2.2.1 (hIO.2 _ hg'.1 (by rw [← hdisc]; exact hr))

end ZInQ.Contrib.OneProof.Ms3StageInverse.R10Quad
