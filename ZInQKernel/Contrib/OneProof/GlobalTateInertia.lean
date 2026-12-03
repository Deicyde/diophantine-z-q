import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.FrobeniusConj
import ZInQKernel.Contrib.RC53Assist.DivisionPoints.Support
import ZInQKernel.Contrib.CloudB3RC53.Finiteness.TwoInSupportCompositum

/-!
# Inertia in Frobenius calibration

The restricted converse compares the two Frobenius matrices at a split moving prime
(manuscript lines 4066–4072). The comparison uses the good-reduction implication of
Silverman, *The Arithmetic of Elliptic Curves*, VII.7.1, for the inertia group of a prime
of the algebraic integers in `ℚ̄`.

A finite normal field containing the coordinates of a torsion point suffices. Inertia
restricts to inertia at the contracted prime, where reduction fixes every point killed by
a power of two. Passing through the finite levels gives the identity matrix on the Tate
module used in the calibration.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Blocks

open NumberField IsDedekindDomain WeierstrassCurve
open scoped WeierstrassCurve
open ZInQ.Manuscript.RC.AddressGenuine (Zbar)
open ZInQ.Manuscript.RC.PrintsArith (GalQ Qbar coe_proj_tateRep tateRep)
open ZInQ.Manuscript.RC.DivisionPoints (exists_mem_inertiaSubgroup map_eq_self_of_valuation)
open ZInQ.Manuscript.RC.TateWiring (tateMatrix)
open ZInQ.Contrib.CloudB3RC53.Finiteness (map_mem_inertia_comap)

/-- Inertia above an odd prime of good reduction fixes each two-power torsion point. -/
private theorem map_eq_self_of_mem_inertia_at_good_odd_prime (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (Ez : WeierstrassCurve ℤ) (hEz : Ez.map (Int.castRingHom ℚ) = E)
    (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hΔ : ¬ (r : ℤ) ∣ Ez.Δ)
    (Q : Ideal Zbar) (hQ : Q.IsPrime) (hQr : Q.under ℤ = Ideal.span {(r : ℤ)})
    (σ : GalQ) (hσ : σ ∈ Q.inertia GalQ)
    (n : ℕ) (P : (E⁄Qbar).toAffine.Point) (hP : (2 ^ n : ℕ) • P = 0) :
    Affine.Point.map (W' := E) σ.toAlgHom P = P := by
  classical
  let F := IntermediateField.adjoin ℚ {Affine.Point.xCoord P, Affine.Point.yCoord P}
  letI : FiniteDimensional ℚ F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let L := IntermediateField.normalClosure ℚ F Qbar
  letI : NumberField L := NumberField.of_module_finite ℚ L
  have hFL : F ≤ L := IntermediateField.le_normalClosure F
  obtain ⟨P', hP'⟩ := (Affine.Point.exists_map_eq_iff P L.val).2
    ⟨⟨⟨_, hFL (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _))⟩, rfl⟩,
      ⟨⟨_, hFL (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ rfl))⟩, rfl⟩⟩
  have hPzero : (2 ^ n : ℕ) • P' = 0 := by
    apply Affine.Point.map_injective (W' := E) L.val
    rw [map_nsmul, hP', hP, map_zero]
  let f : 𝓞 L →+* Zbar := RingOfIntegers.mapRingHom L.val.toRingHom
  let q := Q.comap f
  have hmem (a : ℤ) : (a : 𝓞 L) ∈ q ↔ (r : ℤ) ∣ a := by
    change f (a : 𝓞 L) ∈ Q ↔ _
    rw [map_intCast]
    change a ∈ Q.under ℤ ↔ _
    rw [hQr, Ideal.mem_span_singleton]
  have hqne : q ≠ ⊥ := by
    intro hq
    have hm : (r : 𝓞 L) ∈ q := by
      simpa only [Int.cast_natCast] using (hmem (r : ℤ)).2 (dvd_refl (r : ℤ))
    have hrne : (r : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
    exact hrne (by simpa [hq] using hm)
  letI : Q.IsPrime := hQ
  let u : HeightOneSpectrum (𝓞 L) := ⟨q, Ideal.comap_isPrime f Q, hqne⟩
  have h2 : (2 : 𝓞 L) ∉ u.asIdeal := by
    intro h
    have hd : (r : ℤ) ∣ ((2 : ℕ) : ℤ) := (hmem 2).1 h
    rcases (Nat.dvd_prime Nat.prime_two).1 (Int.natCast_dvd_natCast.1 hd) with h1 | h2
    · exact hr.ne_one h1
    · exact hr2 h2
  have hn : ((2 ^ n : ℕ) : 𝓞 L) ∉ u.asIdeal := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact fun h => h2 (u.isPrime.mem_of_pow_mem n h)
  let τ := σ.restrictNormal L
  have hτ : τ ∈ q.inertia (L ≃ₐ[ℚ] L) :=
    map_mem_inertia_comap f (AlgEquiv.restrictNormalHom L) (fun g x => by
      apply RingOfIntegers.ext
      change L.val (g.restrictNormal L (x : L)) = g (L.val (x : L))
      exact AlgEquiv.restrictNormal_commutes g L (x : L)) Q hσ
  have hcong (g : L ≃ₐ[ℚ] L) (hg : g ∈ q.inertia (L ≃ₐ[ℚ] L)) (x : 𝓞 L) :
      ∃ y : 𝓞 L, algebraMap (𝓞 L) L y = g (algebraMap (𝓞 L) L x) ∧
        y - x ∈ u.asIdeal :=
    ⟨g • x, algebraMap_galRestrict_apply ℤ g x, Ideal.mem_inertia.1 hg x⟩
  obtain ⟨ι, hι, hιτ⟩ := exists_mem_inertiaSubgroup u τ (hcong τ hτ)
    (hcong τ⁻¹ (inv_mem hτ))
  have hval (a : ℤ) : u.valuation L (algebraMap ℚ L (a : ℚ)) ≤ 1 := by
    simpa only [map_intCast] using u.valuation_le_one (K := L) (a : 𝓞 L)
  have hdisc : u.valuation L (algebraMap ℚ L E.Δ) = 1 := by
    rw [← hEz, map_Δ]
    change u.valuation L (algebraMap ℚ L (Ez.Δ : ℚ)) = 1
    rw [map_intCast, ← map_intCast (algebraMap (𝓞 L) L), u.valuation_eq_one_iff_notMem]
    exact fun h => hΔ ((hmem Ez.Δ).1 h)
  have hfix : Affine.Point.map (W' := E) (ι : L ≃ₐ[ℚ] L).toAlgHom P' = P' :=
    map_eq_self_of_valuation u E
      (by simpa only [← hEz, map_a₁] using hval Ez.a₁)
      (by simpa only [← hEz, map_a₂] using hval Ez.a₂)
      (by simpa only [← hEz, map_a₃] using hval Ez.a₃)
      (by simpa only [← hEz, map_a₄] using hval Ez.a₄)
      (by simpa only [← hEz, map_a₆] using hval Ez.a₆) hdisc hn hι
      (by rw [hPzero, map_zero])
  have hcomm : σ.toAlgHom.comp L.val = L.val.comp τ.toAlgHom :=
    AlgHom.ext fun x => (AlgEquiv.restrictNormal_commutes σ L x).symm
  rw [← hP', Affine.Point.map_map, hcomm, ← Affine.Point.map_map, ← hιτ, hfix]

/-- The inertia input used to compare the two Tate-module Frobenius matrices. -/
theorem tateInertiaTrivialPrint_proved : TateInertiaTrivialPrint := by
  intro E _ Ez hEz r hr hr2 hΔ Q hQ hQr σ hσ
  have hrep : tateRep E 2 σ = 1 := by
    refine LinearMap.ext fun x => TauCeti.TateModule.ext fun n => Subtype.ext ?_
    rw [coe_proj_tateRep, Module.End.one_apply]
    exact map_eq_self_of_mem_inertia_at_good_odd_prime E Ez hEz r hr hr2 hΔ Q hQ hQr σ hσ n _
      (AddSubgroup.torsionBy.nsmul_iff.mp (TauCeti.TateModule.proj n x).2)
  rw [tateMatrix, hrep, LinearMap.toMatrix_one]

#print axioms tateInertiaTrivialPrint_proved

end ZInQ.Contrib.OneProof.Ms2Calibration.Blocks
