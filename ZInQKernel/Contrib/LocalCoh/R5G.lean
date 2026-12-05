import ZInQKernel.Contrib.LocalCoh.GoodRedTransport
import ZInQKernel.Contrib.LocalCoh.R5Ur
import ZInQKernel.Contrib.LocalCoh.FrobLift

/-!
# R5 at the curve: `H¹(K_v, E[2^i]) / κ(E(K_v)) ≃+ ker(σ − q)` (lane C)

**`nonempty_quotKummer_equiv_kerSubQ`** (PROVED from the counted prints): for `B/K_v` with good
reduction (Tau Ceti's integral-model classes), `v ∤ 2`, `n = 2^i`, an arithmetic Frobenius lift
`σ` and `q = |k_v|`,

`H¹(K_v, B[n]) ⧸ κ(B(K_v)) ≃+ ker(σ − q on B[n])`.

Route: the Kummer image is its own annihilator for the perfect Tate pairing (counted prints), so
`H¹/κ ≃ Hom(κ, ℤ/n)`; `κ = H¹_ur` (`KumUr`); evaluation at `σ` is injective on `H¹_ur`
(`R5Ur`) and `|H¹_ur| = |B(K_v)[n]| = |ker(σ − 1)| = |B[n]/(σ − 1)|` (main's
`natCard_unramifiedTorsionCohomology`), so `H¹_ur ≃ B[n]/(σ − 1)`; and `Hom(B[n]/(σ − 1), ℤ/n) ≃
ker(σ − q)` by the Weil pairing (`FinDual`). The iso is not claimed natural.
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

open NumberField IsDedekindDomain TauCeti TauCeti.ContCohomology ValuativeRel WeierstrassCurve
open ZInQ.Contrib.RC53Assist.DerivedKummer
open ZInQ.Contrib.CloudB3RC53.Duality (localTatePairing)

section R5G

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

open scoped Classical in
/-- **R5 at the curve.** PROVED. -/
theorem nonempty_quotKummer_equiv_kerSubQ
    (hPf : MilneFiniteLocalDualityPrint) (hPL : MilneLocalDualityPrint)
    (q28 : ZInQ.Contrib.OneProof.Ms7E24.MilneADT_I_2_8_p26) (h2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (B : WeierstrassCurve (v.adicCompletion K)) [IsIntegral 𝒪[v.adicCompletion K] B]
    [(integralModel 𝒪[v.adicCompletion K] B).IsElliptic] (i : ℕ)
    {σ : Field.absoluteGaloisGroup (v.adicCompletion K)}
    (hσ : IsArithFrobeniusLift (v.adicCompletion K) σ) :
    haveI := ZInQ.Contrib.GaloisPT.ShaBridge.isElliptic_of_good B
    Nonempty (H1 (AbsoluteGaloisGroup (v.adicCompletion K)) (B.TorsionCoeff (2 ^ i)) ⧸
        (B.kummerMap (2 ^ i)
          (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)))).range ≃+
      (subQ (sigmaT B (2 ^ i) (absoluteGaloisGroupRestrictEquiv (v.adicCompletion K) σ))
        (Nat.card (IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer))).ker) := by
  have := ZInQ.Contrib.GaloisPT.ShaBridge.isElliptic_of_good B
  have hn : IsUnit (((2 ^ i : ℕ)) : v.adicCompletion K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero))
  have : NeZero (2 ^ i) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hfinT : Finite (B.TorsionCoeff (2 ^ i)) := finite_torsionCoeff B (2 ^ i) hn
  have hT := torsionCoeff_nsmul_eq B (2 ^ i)
  obtain ⟨hfin, -, hflip, -⟩ := hPf _ B (2 ^ i) hn
  have hH : ∀ y : H1 (AbsoluteGaloisGroup (v.adicCompletion K)) (B.TorsionCoeff (2 ^ i)),
      (2 ^ i) • y = 0 := nsmul_H1_eq_zero hT
  obtain ⟨D⟩ := hPL _ B
  -- the Kummer image is its own annihilator
  let w : H1 (AbsoluteGaloisGroup (v.adicCompletion K)) (B.TorsionCoeff (2 ^ i)) →+
      H1 (AbsoluteGaloisGroup (v.adicCompletion K)) (B.TorsionCoeff (2 ^ i)) →+ ZMod (2 ^ i) :=
    (charactersToZMod (2 ^ i) hH).toAddMonoidHom.comp (localTatePairing B (2 ^ i) hn).flip
  have hw : Function.Bijective w := (charactersToZMod (2 ^ i) hH).bijective.comp hflip
  have hK : annL w (B.kummerMap (2 ^ i) hn).range = (B.kummerMap (2 ^ i) hn).range := by
    ext y
    rw [mem_annL, kummer_exact_annihilator B D (2 ^ i) hn y]
    exact forall₂_congr fun x _ => charactersToZMod_eq_zero_iff (2 ^ i) hH _ x
  let e1 := quotSelfAnnEquiv hH w hw _ hK
  -- `κ = H¹_ur`, and inertia is trivial on `B[n]`
  have hKU := range_kummerMap_eq_unramifiedTorsionCohomology v hPf hPL q28 h2 B i
  have hmres : ((2 ^ i : ℕ) : IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer)
      ≠ 0 := by
    rw [Nat.cast_pow]; exact pow_ne_zero _ (two_ne_zero_residue v h2)
  have hI : ∀ g ∈ inertiaSubgroup (v.adicCompletion K), ∀ t : B.TorsionCoeff (2 ^ i),
      absoluteGaloisGroupRestrictEquiv (v.adicCompletion K) g • t = t := fun g hg t =>
    ZInQ.Contrib.GaloisPT.ShaBridge.smul_torsionCoeff_eq_self_of_mem_inertiaSep B (2 ^ i) hmres
      ⟨g, hg, rfl⟩ t
  have hfix := fixed_iff_of_isArithFrobeniusLift hσ hI
  -- evaluation at `σ` identifies `κ` with `B[n] ⧸ (σ − 1)`
  let τ := absoluteGaloisGroupRestrictEquiv (v.adicCompletion K) σ
  let ev : (B.kummerMap (2 ^ i) hn).range →+
      B.TorsionCoeff (2 ^ i) ⧸ (subOne (sigmaT B (2 ^ i) τ)).range :=
    (evalFrob (B.TorsionCoeff (2 ^ i)) τ).comp (B.kummerMap (2 ^ i) hn).range.subtype
  have hinj : Function.Injective ev := by
    intro x y hxy
    have hx : (x : H1 (AbsoluteGaloisGroup (v.adicCompletion K)) (B.TorsionCoeff (2 ^ i))) - y ∈
        urSub (F := v.adicCompletion K) (B.TorsionCoeff (2 ^ i)) := by
      exact hKU.le (sub_mem x.2 y.2)
    have h := eq_zero_of_evalFrob_eq_zero hσ hI hx
      (by rw [map_sub]; exact sub_eq_zero.mpr hxy)
    exact Subtype.ext (sub_eq_zero.mp h)
  have hH0 : H0 (AbsoluteGaloisGroup (v.adicCompletion K)) (B.TorsionCoeff (2 ^ i)) =
      (subOne (sigmaT B (2 ^ i) τ)).ker := by
    ext t
    rw [AddMonoidHom.mem_ker, subOne_apply, sub_eq_zero]
    exact hfix t
  have c1 : Nat.card (B.kummerMap (2 ^ i) hn).range =
      Nat.card (AddSubgroup.torsionBy B.toAffine.Point ((2 ^ i : ℕ) : ℤ)) := by
    rw [hKU]
    exact ZInQ.Contrib.GaloisPT.ShaBridge.natCard_unramifiedTorsionCohomology B (2 ^ i) hmres
  have c2 : Nat.card (AddSubgroup.torsionBy B.toAffine.Point ((2 ^ i : ℕ) : ℤ)) =
      Nat.card (subOne (sigmaT B (2 ^ i) τ)).ker := by
    rw [← hH0]
    exact Nat.card_congr (DegreeZero.torsionH0Equiv B (2 ^ i)).toEquiv
  have c3 : Nat.card (B.TorsionCoeff (2 ^ i) ⧸ (subOne (sigmaT B (2 ^ i) τ)).range) =
      Nat.card (subOne (sigmaT B (2 ^ i) τ)).ker := by
    have h2' := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (subOne (sigmaT B (2 ^ i) τ)).range
    have h3 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (subOne (sigmaT B (2 ^ i) τ)).ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange
      (subOne (sigmaT B (2 ^ i) τ))).toEquiv] at h3
    have hpos : 0 < Nat.card (subOne (sigmaT B (2 ^ i) τ)).range := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [← h2', h3, mul_comm]
  have hbij : Function.Bijective ev :=
    hinj.bijective_of_nat_card_le (by rw [c1, c2, c3])
  let e2 := AddEquiv.ofBijective ev hbij
  -- `Hom(B[n] ⧸ (σ − 1), ℤ/n) ≃ ker(σ − q)` by the Weil pairing
  have hqres := (ZInQ.Manuscript.RC.Local.natCard_residueField_adicCompletion K v).symm
  have hp2 := ZInQ.Manuscript.RC.Local.ringChar_residueField_ne_two h2
  have hpprime : (ringChar
      (IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer)).Prime :=
    (CharP.char_is_prime_or_zero
      (IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer)
      _).resolve_right (CharP.char_ne_zero_of_finite
      (IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer) _)
  have hcop : (2 ^ i).Coprime (ringChar
      (IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer)) :=
    Nat.Coprime.pow_left i ((Nat.coprime_primes Nat.prime_two hpprime).mpr (Ne.symm hp2))
  have hcyc : ∀ x : KummerCoeff (v.adicCompletion K) (2 ^ i), τ • x =
      Nat.card (IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer) • x :=
    fun x => restrictEquiv_smul_kummerCoeff hσ hcop x
  have hqodd : Odd (Nat.card (IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer)) :=
    ZInQ.Manuscript.RC.Local.odd_natCard_residueField h2
  have hqc : Nat.Coprime
      (Nat.card (IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer)) (2 ^ i) :=
    (Nat.coprime_two_right.mpr hqodd).pow_right i
  set u := ZMod.unitOfCoprime _ hqc
  have hqq' : (((Nat.card (IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer)) *
      ((u⁻¹ : (ZMod (2 ^ i))ˣ) : ZMod (2 ^ i)).val : ℕ) : ZMod (2 ^ i)) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime _ hqc, Units.mul_inv]
  have hqT : ∀ t : B.TorsionCoeff (2 ^ i),
      ((Nat.card (IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer)) *
        ((u⁻¹ : (ZMod (2 ^ i))ˣ) : ZMod (2 ^ i)).val) • t = t := fun t => by
    let _ := AddCommGroup.zmodModule hT
    rw [← Nat.cast_smul_eq_nsmul (ZMod (2 ^ i)), hqq', one_smul]
  have hker := ker_subQ_eq_annL_range_subOne (weilZ B (2 ^ i) hn) (weilZ_bijective B (2 ^ i) hn)
    (sigmaT B (2 ^ i) τ) _ (weilZ_smul B (2 ^ i) hn τ _ hcyc) _ hqT hqq'
  let e3 := annLEquivHom (weilZ B (2 ^ i) hn) (weilZ_bijective B (2 ^ i) hn)
    (subOne (sigmaT B (2 ^ i) τ)).range
  exact ⟨e1.trans ((AddEquiv.addMonoidHomCongrLeft e2).trans
    (e3.symm.trans (AddEquiv.addSubgroupCongr hker.symm)))⟩

end R5G

end ZInQ.Contrib.LocalCoh
