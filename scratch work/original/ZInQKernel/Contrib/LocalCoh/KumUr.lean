import ZInQKernel.Contrib.LocalCoh.R5Dual
import ZInQKernel.Contrib.LocalCoh.LocH
import ZInQKernel.Contrib.LocalCoh.FrobH2
import ZInQKernel.Contrib.OneProof.UnramifiedKummerGood
import ZInQKernel.Contrib.OneProof.Ms7E24.Local.AdicCompletion
import ZInQKernel.Contrib.OneProof.RC.Local.TamePlaceBridge

/-!
# At a good odd place the Kummer image is the unramified subgroup (lane C, R5, shared lemma)

**`range_kummerMap_eq_unramifiedTorsionCohomology`** (PROVED from the counted prints): for a
number field `K`, a place `v ∤ 2`, an elliptic curve `B/K_v` with good reduction (Tau Ceti's
integral-model classes) and `m = 2^i`, the Kummer image `κ(B(K_v)) ⊆ H¹(K_v, B[m])` equals the
unramified subgroup. No Lang / Milne I.3.8 input: main's `range_kummerMap_eq_unramifiedTorsionCohomology_of_card`
reduces it to `|B(K_v)/m| = |B(K_v)[m]|`, which follows here from

* `natCard_H2_eq` (finite duality print): `|H²| = |B(F)[m]|`;
* `natCard_kummer_mul_self` (finite duality and local duality prints): `|κ|² = |H¹|` (the Kummer
  image is its exact annihilator for the perfect Tate pairing);
* `natCard_H1_eq_mul` (Milne ADT I.2.8, `q28`): `|H¹| = |H⁰| · |H²|` (`m` is a unit at `v`);
* `|H⁰| = |B(F)[m]|` (main's `torsionH0Equiv`).

Counted inputs: `DerivedKummer.MilneFiniteLocalDualityPrint` (`B.milneFiniteLocalDuality`),
`DerivedKummer.MilneLocalDualityPrint` (`B.milneLocalDuality` through its proved LevelwiseSign
bridge), `Ms7E24.MilneADT_I_2_8_p26` (`q28`). Kinds: PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

open NumberField IsDedekindDomain TauCeti TauCeti.ContCohomology ValuativeRel
open ZInQ.Contrib.RC53Assist.DerivedKummer
open ZInQ.Contrib.CloudB3RC53.Duality (localTatePairing)

section Counts

variable {F : Type} [Field F] [DecidableEq F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (B : WeierstrassCurve F) [B.IsElliptic] (n : ℕ)
  (hn : IsUnit (n : F))

include hn in
omit [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] in
theorem finite_torsionBy_point : Finite (AddSubgroup.torsionBy B.toAffine.Point (n : ℤ)) := by
  have := hn.neZero_natCast
  exact Finite.of_injective _ (B.baseTorsionCoeff_injective n)

include hn in
/-- **`|H²(F, B[n])| = |B(F)[n]|`** (the finite duality print). PROVED. -/
theorem natCard_H2_eq (hP : MilneFiniteLocalDualityPrint) :
    Nat.card (H2 (AbsoluteGaloisGroup F) (B.TorsionCoeff n)) =
      Nat.card (AddSubgroup.torsionBy B.toAffine.Point (n : ℤ)) := by
  have : NeZero n := hn.neZero_natCast
  have := finite_torsionBy_point B n hn
  obtain ⟨-, -, -, e1, -⟩ := hP F B n hn
  have hX : ∀ x : AddSubgroup.torsionBy B.toAffine.Point (n : ℤ), n • x = 0 := fun x =>
    Subtype.ext (by simp)
  rw [Nat.card_congr e1.toEquiv, Nat.card_congr (charactersToZMod n hX).toEquiv,
    natCard_hom_zmod hX]

omit [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [B.IsElliptic] in
/-- `|H⁰(F, B[n])| = |B(F)[n]|`. PROVED. -/
theorem natCard_H0_eq :
    Nat.card (H0 (AbsoluteGaloisGroup F) (B.TorsionCoeff n)) =
      Nat.card (AddSubgroup.torsionBy B.toAffine.Point (n : ℤ)) :=
  (Nat.card_congr (DegreeZero.torsionH0Equiv B n).toEquiv).symm

omit [CharZero F] [B.IsElliptic] in
theorem charactersToZMod_eq_zero_iff [NeZero n] {V : Type} [AddCommGroup V]
    (hV : ∀ v : V, n • v = 0) (φ : V →+ RationalCircle) (x : V) :
    charactersToZMod n hV φ x = 0 ↔ φ x = 0 := by
  constructor
  · intro h
    have := charactersToZMod_apply n hV φ x
    rw [h, map_zero] at this
    exact this.symm
  · intro h
    change circleTorsionEquiv n ((charactersIntoTorsion n hV φ) x) = 0
    rw [show (charactersIntoTorsion n hV φ) x = 0 from Subtype.ext h, map_zero]

include hn in
/-- **`|κ(B(F))|² = |H¹(F, B[n])|`**: the Kummer image is its exact annihilator for the perfect
Tate pairing. PROVED from the two prints. -/
theorem natCard_kummer_mul_self (hPf : MilneFiniteLocalDualityPrint)
    (hPL : MilneLocalDualityPrint) :
    Nat.card (B.kummerMap n hn).range * Nat.card (B.kummerMap n hn).range =
      Nat.card (H1 (AbsoluteGaloisGroup F) (B.TorsionCoeff n)) := by
  have : NeZero n := hn.neZero_natCast
  obtain ⟨hfin, -, hflip, -⟩ := hPf F B n hn
  have hH : ∀ y : H1 (AbsoluteGaloisGroup F) (B.TorsionCoeff n), n • y = 0 :=
    nsmul_H1_eq_zero (torsionCoeff_nsmul_eq B n)
  obtain ⟨D⟩ := hPL F B
  let w : H1 (AbsoluteGaloisGroup F) (B.TorsionCoeff n) →+
      H1 (AbsoluteGaloisGroup F) (B.TorsionCoeff n) →+ ZMod n :=
    (charactersToZMod n hH).toAddMonoidHom.comp (localTatePairing B n hn).flip
  have hw : Function.Bijective w := (charactersToZMod n hH).bijective.comp hflip
  have hK : annL w (B.kummerMap n hn).range = (B.kummerMap n hn).range := by
    ext y
    rw [mem_annL, kummer_exact_annihilator B D n hn y]
    refine forall₂_congr fun x _ => ?_
    exact charactersToZMod_eq_zero_iff n hH _ x
  exact natCard_mul_self_of_annL_eq hH w hw _ hK

end Counts

section Euler

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- `2` is a unit of `𝒪[K_v]` at `v ∤ 2`. PROVED. -/
theorem two_ne_zero_residue (h2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    ((2 : ℕ) : IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer) ≠ 0 := by
  intro h0
  have hp2 := ZInQ.Manuscript.RC.Local.ringChar_residueField_ne_two h2
  have hdvd : ringChar (IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer) ∣ 2 :=
    (ringChar.spec _ 2).mp h0
  have hpprime : (ringChar
      (IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer)).Prime :=
    (CharP.char_is_prime_or_zero
      (IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer) _).resolve_right
      (CharP.char_ne_zero_of_finite
        (IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer) _)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hpprime Nat.prime_two).mp hdvd)

/-- `m = 2^k` is a unit of the integers of `K_v`'s `MilneP26` structure at `v ∤ 2`, so
`(R : mR) = 1`. PROVED. -/
theorem natCard_ordRing_quot_two_pow (h2 : (2 : 𝓞 K) ∉ v.asIdeal)
    {ord : AddValuation (v.adicCompletion K) (WithTop ℤ)}
    (hring : (ZInQ.Contrib.OneProof.Ms7E24.ordRing ord).toSubring =
      (valuation (v.adicCompletion K)).integer) (k : ℕ) :
    Nat.card (ZInQ.Contrib.OneProof.Ms7E24.ordRing ord ⧸
      Ideal.span {((2 ^ k : ℕ) : ZInQ.Contrib.OneProof.Ms7E24.ordRing ord)}) = 1 := by
  have hres : IsLocalRing.residue _ ((2 : ℕ) : ↥(valuation (v.adicCompletion K)).integer) ≠ 0 := by
    rw [map_natCast]; exact two_ne_zero_residue v h2
  have hv1 : valuation (v.adicCompletion K) (2 : v.adicCompletion K) = 1 := by
    have := ((Valuation.integer.integers (valuation (v.adicCompletion K))).isUnit_iff_valuation_eq_one).mp
      ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hres)
    rwa [map_natCast, Nat.cast_ofNat] at this
  have hinv : ((2 : v.adicCompletion K))⁻¹ ∈ (valuation (v.adicCompletion K)).integer := by
    rw [Valuation.mem_integer_iff, map_inv₀, hv1, inv_one]
  have hinv' : ((2 : v.adicCompletion K))⁻¹ ∈ (ZInQ.Contrib.OneProof.Ms7E24.ordRing ord).toSubring := by
    rw [hring]; exact hinv
  have h20 : (2 : v.adicCompletion K) ≠ 0 := two_ne_zero
  have hunit : IsUnit ((2 : ℕ) : ZInQ.Contrib.OneProof.Ms7E24.ordRing ord) := by
    refine ⟨⟨(2 : ℕ), ⟨_, hinv'⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · change ((2 : ℕ) : v.adicCompletion K) * 2⁻¹ = 1
      rw [Nat.cast_ofNat]; exact mul_inv_cancel₀ h20
    · change (2 : v.adicCompletion K)⁻¹ * ((2 : ℕ) : v.adicCompletion K) = 1
      rw [Nat.cast_ofNat]; exact inv_mul_cancel₀ h20
  have hunitk : IsUnit ((2 ^ k : ℕ) : ZInQ.Contrib.OneProof.Ms7E24.ordRing ord) := by
    rw [Nat.cast_pow]; exact hunit.pow k
  rw [(Ideal.span_singleton_eq_top).mpr hunitk]
  have : Subsingleton (ZInQ.Contrib.OneProof.Ms7E24.ordRing ord ⧸
      (⊤ : Ideal (ZInQ.Contrib.OneProof.Ms7E24.ordRing ord))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  exact Nat.card_unique

/-- **`|H¹| = |H⁰| · |H²|`** for `B[2^i]` over `K_v`, `v ∤ 2` (Milne ADT I.2.8, the counted
`q28`, applied to `B[2^i]` viewed as a `Gal(K̄_v/K_v)`-module). PROVED. -/
theorem natCard_H1_eq_mul (q28 : ZInQ.Contrib.OneProof.Ms7E24.MilneADT_I_2_8_p26)
    (h2 : (2 : 𝓞 K) ∉ v.asIdeal) (B : WeierstrassCurve (v.adicCompletion K)) [B.IsElliptic]
    (i : ℕ) :
    Nat.card (H1 (AbsoluteGaloisGroup (v.adicCompletion K)) (B.TorsionCoeff (2 ^ i))) =
      Nat.card (H0 (AbsoluteGaloisGroup (v.adicCompletion K)) (B.TorsionCoeff (2 ^ i))) *
        Nat.card (H2 (AbsoluteGaloisGroup (v.adicCompletion K)) (B.TorsionCoeff (2 ^ i))) := by
  have hn : IsUnit (((2 ^ i : ℕ)) : v.adicCompletion K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero))
  let ρ : Field.absoluteGaloisGroup (v.adicCompletion K) →ₜ* AbsoluteGaloisGroup (v.adicCompletion K) :=
    absoluteGaloisGroupRestrictEquiv (v.adicCompletion K)
  have hfin : Finite (B.TorsionCoeff (2 ^ i)) := finite_torsionCoeff B (2 ^ i) hn
  have : Finite (ZInQ.Manuscript.RC.SelmerComplex.ResMod ρ (B.TorsionCoeff (2 ^ i))) := hfin
  obtain ⟨ord, hord, hring⟩ := ZInQ.Contrib.OneProof.Ms7E24.exists_milneP26_Kv K v
  have h := q28 (v.adicCompletion K) ord hord
    (ZInQ.Manuscript.RC.SelmerComplex.ResMod ρ (B.TorsionCoeff (2 ^ i)))
  let eM : ZInQ.Manuscript.RC.SelmerComplex.ResMod ρ (B.TorsionCoeff (2 ^ i)) ≃+
      B.TorsionCoeff (2 ^ i) := AddEquiv.refl _
  have he : ∀ (σ : Field.absoluteGaloisGroup (v.adicCompletion K))
      (m : ZInQ.Manuscript.RC.SelmerComplex.ResMod ρ (B.TorsionCoeff (2 ^ i))),
      eM (σ • m) = absoluteGaloisGroupRestrictEquiv (v.adicCompletion K) σ • eM m := fun σ m => by
    rw [ZInQ.Manuscript.RC.SelmerComplex.ResMod.smul_def]; rfl
  have c1 := (Nat.card_congr (ZInQ.Manuscript.RC.SelmerComplex.contH1AddEquiv ℤ
      (Field.absoluteGaloisGroup (v.adicCompletion K))
      (ZInQ.Manuscript.RC.SelmerComplex.ResMod ρ (B.TorsionCoeff (2 ^ i)))).toEquiv).trans
    (Nat.card_congr (explicitH1AbsEquiv eM he).toEquiv)
  have c2 := (Nat.card_congr (ZInQ.Manuscript.RC.SelmerComplex.contH2AddEquiv ℤ
      (Field.absoluteGaloisGroup (v.adicCompletion K))
      (ZInQ.Manuscript.RC.SelmerComplex.ResMod ρ (B.TorsionCoeff (2 ^ i)))).toEquiv).trans
    (Nat.card_congr (explicitH2AbsEquiv eM he).toEquiv)
  have e0 : H0 (Field.absoluteGaloisGroup (v.adicCompletion K))
      (ZInQ.Manuscript.RC.SelmerComplex.ResMod ρ (B.TorsionCoeff (2 ^ i))) ≃
      H0 (AbsoluteGaloisGroup (v.adicCompletion K)) (B.TorsionCoeff (2 ^ i)) :=
    { toFun := fun x => ⟨x.1, fun g => by
        obtain ⟨g', rfl⟩ := (absoluteGaloisGroupRestrictEquiv (v.adicCompletion K)).surjective g
        have hx := x.2 g'
        rw [ZInQ.Manuscript.RC.SelmerComplex.ResMod.smul_def] at hx
        exact hx⟩
      invFun := fun y => ⟨y.1, fun g =>
        y.2 (absoluteGaloisGroupRestrictEquiv (v.adicCompletion K) g)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have c0 := (Nat.card_congr (ZInQ.Manuscript.RC.SelmerComplex.contH0AddEquiv ℤ
      (Field.absoluteGaloisGroup (v.adicCompletion K))
      (ZInQ.Manuscript.RC.SelmerComplex.ResMod ρ (B.TorsionCoeff (2 ^ i)))).toEquiv).trans
    (Nat.card_congr e0)
  have hM : Nat.card (ZInQ.Manuscript.RC.SelmerComplex.ResMod ρ (B.TorsionCoeff (2 ^ i))) =
      2 ^ (2 * i) := by
    change Nat.card (B.TorsionCoeff (2 ^ i)) = _
    rw [B.natCard_torsionCoeff hn, ← pow_mul, mul_comm]
  rw [hM, natCard_ordRing_quot_two_pow v h2 hring (2 * i), c0, c1, c2, Nat.cast_one,
    inv_one] at h
  have hne : (Nat.card (H1 (AbsoluteGaloisGroup (v.adicCompletion K))
      (B.TorsionCoeff (2 ^ i))) : ℚ) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at h
    exact zero_ne_one h
  rw [div_eq_one_iff_eq hne] at h
  exact_mod_cast h.symm

end Euler

section Shared

open WeierstrassCurve

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

open scoped Classical in
/-- **At a good odd place the Kummer image is the unramified subgroup** (shared lemma, p38-free):
for `B/K_v` with good reduction (Tau Ceti's integral-model classes), `v ∤ 2` and `m = 2^i`,
`κ(B(K_v)) = H¹_ur(K_v, B[m])`. PROVED from the counted prints
`B.milneFiniteLocalDuality`, `B.milneLocalDuality` (as `DerivedKummer.MilneLocalDualityPrint`)
and `q28`. -/
theorem range_kummerMap_eq_unramifiedTorsionCohomology
    (hPf : MilneFiniteLocalDualityPrint) (hPL : MilneLocalDualityPrint)
    (q28 : ZInQ.Contrib.OneProof.Ms7E24.MilneADT_I_2_8_p26) (h2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (B : WeierstrassCurve (v.adicCompletion K)) [IsIntegral 𝒪[v.adicCompletion K] B]
    [(integralModel 𝒪[v.adicCompletion K] B).IsElliptic] (i : ℕ) :
    haveI := ZInQ.Contrib.GaloisPT.ShaBridge.isElliptic_of_good B
    (B.kummerMap (2 ^ i)
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)))).range =
      B.unramifiedTorsionCohomology (2 ^ i) := by
  have := ZInQ.Contrib.GaloisPT.ShaBridge.isElliptic_of_good B
  have hn : IsUnit (((2 ^ i : ℕ)) : v.adicCompletion K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero))
  have hmres : ((2 ^ i : ℕ) : 𝓀[v.adicCompletion K]) ≠ 0 := by
    rw [Nat.cast_pow]; exact pow_ne_zero _ (two_ne_zero_residue v h2)
  have hcard : Nat.card (B.toAffine.Point ⧸
      (nsmulAddMonoidHom (α := B.toAffine.Point) (2 ^ i)).range) =
      Nat.card (AddSubgroup.torsionBy B.toAffine.Point ((2 ^ i : ℕ) : ℤ)) := by
    have h1 := ZInQ.Contrib.GaloisPT.ShaBridge.natCard_range_kummerMap B (2 ^ i) hn
    have h2' := natCard_kummer_mul_self B (2 ^ i) hn hPf hPL
    have h3 := natCard_H1_eq_mul v q28 h2 B i
    rw [natCard_H0_eq, natCard_H2_eq B (2 ^ i) hn hPf] at h3
    rw [h1, h3] at h2'
    exact Nat.mul_self_inj.mp h2'
  exact ZInQ.Contrib.GaloisPT.ShaBridge.range_kummerMap_eq_unramifiedTorsionCohomology_of_card
    B (2 ^ i) hmres hcard

end Shared

end ZInQ.Contrib.LocalCoh
