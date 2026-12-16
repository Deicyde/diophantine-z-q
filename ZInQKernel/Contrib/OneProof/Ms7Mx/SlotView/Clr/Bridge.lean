import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.AdicUniq
import ZInQKernel.Contrib.OneProof.Ms7Mx.LimFun.Uprim
import ZInQKernel.Contrib.OneProof.RC.Determinant.OModel
import ZInQKernel.Contrib.TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# The bridge `𝒪 = OO`: the two models of `\widehat{Λ_{(2)}}`

Manuscript `diophantine_zq.tex`: `𝒪 = \widehat{Λ_{(2)}}` (tex 1949, 2748, 3728); the clearing is
over `𝒪[G]` (tex 5509–5516, 5605–5610). The tree has two models of `𝒪`:

* `LimFun.OHat` (`OAt2`): the valuation ring of the completion `KHat` of `Frac Λ` at `(2)`, where
  the start functional `λ` of the pin and of `ClassStart` lives (integral, `a = 0`);
* `Determinant.OO`: the compatible systems of Laurent series modulo `2ⁿ`, where the clearing
  coordinate `specCoord`, `torsion` and the comparison bases live.

Both are `2`-adically complete and separated and contain `Λ_{(2)}` densely, with
`Λ_{(2)} ∩ 2ⁿ(·) = 2ⁿΛ_{(2)}`; hence (`AdicUniq.adicLimEquiv`) they are isomorphic over `Λ_{(2)}`.

* `iotaTwo : Λ_{(2)} →+* OO` (definition), `iotaTwo_algebraMap` (PROVED);
* `mem_span_two_pow_of_map` (PROVED): for a ring map from `Λ_{(2)}` to a domain where `2` is a
  nonzero nonunit, `2ⁿ`-divisibility descends;
* **`oHatEquivOO : OHat ≃+* OO`**, `oAt2EquivOO` (definitions), `oHatEquivOO_algebraMap` (PROVED);
* **`kHatEquivFracOO : KHat ≃+* FractionRing OO`** (definition) with `kHatEquivFracOO_coe`
  (PROVED); in `BridgeLam`: `kHatEquivFracOO_algebraMapLambda`, `lamO`, `lamO_spec`.

No new global instance. Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open IsDedekindDomain
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Rings (LambdaTwo maximalIdeal_lambdaTwo irreducible_two_lambdaTwo)
open ZInQ.Manuscript.RC.Determinant (OO lamToO proj tInv)
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun (KHat OHat OAt2 twoPlace)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun

/-! ### `Λ_{(2)} → OO` -/

/-- The localization `Λ_{(2)} → OO` of `lamToO` (elements prime to `2` are units of `OO`). -/
def iotaTwo : LambdaTwo →+* OO :=
  IsLocalization.lift (M := (Ideal.span {(2 : Lambda)}).primeCompl) (S := LambdaTwo)
    (g := (lamToO : Lambda →+* OO)) fun y =>
      ZInQ.Manuscript.RC.Determinant.isUnit_algebraMap_of_not_mem_span_two y.1 y.2

theorem iotaTwo_algebraMap (a : Lambda) :
    iotaTwo (algebraMap Lambda LambdaTwo a) = lamToO a :=
  IsLocalization.lift_eq _ a

/-! ### Divisibility descends along maps to domains -/

/-- For a ring map from `Λ_{(2)}` to a domain in which `2` is nonzero and not a unit,
`f r ∈ (f 2 ^ n)` forces `r ∈ (2 ^ n)`. PROVED. -/
theorem mem_span_two_pow_of_map {A : Type*} [CommRing A] [IsDomain A] (f : LambdaTwo →+* A)
    (h2 : ¬ IsUnit (f 2)) (h20 : f 2 ≠ 0) (n : ℕ) (r : LambdaTwo)
    (hr : f r ∈ Ideal.span {f 2 ^ n}) : r ∈ Ideal.span {(2 : LambdaTwo) ^ n} := by
  by_cases hr0 : r = 0
  · rw [hr0]
    exact Ideal.zero_mem _
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0
    irreducible_two_lambdaTwo
  rw [Ideal.mem_span_singleton]
  by_cases hk : n ≤ k
  · exact Dvd.dvd.mul_left (pow_dvd_pow 2 hk) _
  · exfalso
    have hk' : k < n := Nat.lt_of_not_le hk
    rw [Ideal.mem_span_singleton, map_mul, map_pow] at hr
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk'
    have hd : f 2 ^ k * f 2 ^ (m + 1) ∣ f 2 ^ k * f u := by
      rw [← pow_add, mul_comm (f 2 ^ k) (f u)]
      exact hr
    have hd' : f 2 ^ (m + 1) ∣ f u := (mul_dvd_mul_iff_left (pow_ne_zero k h20)).mp hd
    have h1 : f 2 ∣ f u := (dvd_pow_self (f 2) (Nat.succ_ne_zero m)).trans hd'
    exact h2 (isUnit_of_dvd_unit h1 ((Units.isUnit u).map f))

/-! ### The two rings -/

theorem twoPlace_asIdeal : twoPlace.asIdeal = Ideal.span {(2 : LambdaTwo)} := by
  rw [← maximalIdeal_lambdaTwo]
  rfl

theorem maximalIdeal_OHat :
    IsLocalRing.maximalIdeal OHat = Ideal.span {algebraMap LambdaTwo OHat 2} := by
  rw [← HeightOneSpectrum.map_asIdeal_adicCompletionIntegers twoPlace, twoPlace_asIdeal,
    Ideal.map_span, Set.image_singleton]

theorem maximalIdeal_OHat_pow (n : ℕ) :
    IsLocalRing.maximalIdeal OHat ^ n = Ideal.span {algebraMap LambdaTwo OHat 2 ^ n} := by
  rw [maximalIdeal_OHat, Ideal.span_singleton_pow]

theorem not_isUnit_algebraMap_two_OHat : ¬ IsUnit (algebraMap LambdaTwo OHat 2) := by
  rw [HeightOneSpectrum.isUnit_algebraMap_adicCompletionIntegers_iff, twoPlace_asIdeal, not_not]
  exact Ideal.mem_span_singleton_self 2

theorem two_ne_zero_lambda : (2 : Lambda) ≠ 0 := fun h => by
  have := congrArg (algebraMap Lambda LambdaTwo) h
  rw [map_ofNat, map_zero] at this
  exact irreducible_two_lambdaTwo.ne_zero this

theorem algebraMap_two_OHat_ne_zero : algebraMap LambdaTwo OHat 2 ≠ 0 := by
  rw [map_ofNat]
  intro h
  have h1 : ((2 : OHat) : KHat) = 0 := by rw [h]; rfl
  have h2 : ((2 : OHat) : KHat) = algebraMap (FractionRing Lambda) KHat
      (algebraMap Lambda (FractionRing Lambda) 2) := by
    rw [map_ofNat, map_ofNat]
    rfl
  rw [h2] at h1
  have h3 := (map_eq_zero_iff _ (algebraMap (FractionRing Lambda) KHat).injective).mp h1
  have h4 := (map_eq_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).mp h3
  exact two_ne_zero_lambda h4

theorem not_isUnit_two_OO : ¬ IsUnit (2 : OO) := by
  intro h
  have h1 := ((ZInQ.Manuscript.RC.Determinant.isUnit_iff_forall_isUnit_proj (2 : OO)).mp h) 1
  rw [map_ofNat] at h1
  have h0 : (2 : LaurentSeries (ZMod (2 ^ 1))) = 0 := by
    simpa using ZInQ.Manuscript.RC.Determinant.OModel.two_pow_eq_zero_laurent 1
  rw [h0] at h1
  have : Fact (1 < 2 ^ 1) := ⟨by norm_num⟩
  exact not_isUnit_zero h1

theorem iotaTwo_two : iotaTwo 2 = 2 := map_ofNat iotaTwo 2

/-! ### Density -/

theorem dense_OHat (n : ℕ) (s : OHat) :
    ∃ r : LambdaTwo, s - algebraMap LambdaTwo OHat r ∈ IsLocalRing.maximalIdeal OHat ^ n := by
  have hopen : IsOpen {x : OHat | s - x ∈ IsLocalRing.maximalIdeal OHat ^ n} :=
    (HeightOneSpectrum.isOpen_maximalIdeal_pow_adicCompletionIntegers twoPlace n).preimage
      (continuous_const.sub continuous_id)
  obtain ⟨r, hr⟩ := (HeightOneSpectrum.denseRange_algebraMap_adicCompletionIntegers
    twoPlace).exists_mem_open hopen ⟨s, by simp⟩
  exact ⟨r, hr⟩

theorem lamToO_X_mul_tInv_pow (j : ℕ) : lamToO (PowerSeries.X ^ j) * tInv ^ j = 1 := by
  rw [map_pow, ← mul_pow]
  rw [← ZInQ.Manuscript.RC.Determinant.algebraMap_eq_lamToO,
    ZInQ.Manuscript.RC.Determinant.algebraMap_X_mul_tInv, one_pow]

theorem X_not_mem_span_two : (PowerSeries.X : Lambda) ∉ Ideal.span {(2 : Lambda)} := by
  rw [Ideal.mem_span_singleton]
  intro hd
  have h1 := ((ZInQ.Manuscript.RC.Rings.two_pow_dvd_iff_forall_coeff 1 PowerSeries.X).mp
      (by rw [pow_one]; exact hd)) 1
  rw [pow_one, PowerSeries.coeff_X] at h1
  simp only [↓reduceIte] at h1
  have h2 := map_dvd (PadicInt.toZMod (p := 2)) h1
  rw [map_ofNat, map_one] at h2
  exact absurd h2 (by decide)

theorem X_pow_not_mem_span_two (j : ℕ) : (PowerSeries.X : Lambda) ^ j ∉ Ideal.span {(2 : Lambda)} :=
  fun h => X_not_mem_span_two (ZInQ.Manuscript.RC.Rings.isPrime_span_two_lambda.mem_of_pow_mem j h)

/-- The element `t^{-j}` of `Λ_{(2)}`. -/
def tInvTwo (j : ℕ) : LambdaTwo :=
  IsLocalization.mk' LambdaTwo (1 : Lambda)
    (⟨PowerSeries.X ^ j, X_pow_not_mem_span_two j⟩ : (Ideal.span {(2 : Lambda)}).primeCompl)

theorem iotaTwo_tInvTwo (j : ℕ) : iotaTwo (tInvTwo j) = tInv ^ j := by
  have h1 : iotaTwo (algebraMap Lambda LambdaTwo (PowerSeries.X ^ j)) * iotaTwo (tInvTwo j) = 1 := by
    rw [← map_mul]
    have : algebraMap Lambda LambdaTwo (PowerSeries.X ^ j) * tInvTwo j = 1 := by
      unfold tInvTwo
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one]
      exact IsLocalization.mk'_self' LambdaTwo
        (x := (⟨PowerSeries.X ^ j, X_pow_not_mem_span_two j⟩ :
          (Ideal.span {(2 : Lambda)}).primeCompl))
    rw [this, map_one]
  rw [iotaTwo_algebraMap] at h1
  have h2 := lamToO_X_mul_tInv_pow j
  calc iotaTwo (tInvTwo j) = (tInv ^ j * lamToO (PowerSeries.X ^ j)) * iotaTwo (tInvTwo j) := by
        rw [mul_comm (tInv ^ j), h2, one_mul]
    _ = tInv ^ j * (lamToO (PowerSeries.X ^ j) * iotaTwo (tInvTwo j)) := by ring
    _ = tInv ^ j := by rw [h1, mul_one]

theorem proj_iotaTwo_lift (n j : ℕ) (a : Lambda) :
    proj n (iotaTwo (algebraMap Lambda LambdaTwo a * tInvTwo j)) =
      HahnSeries.ofPowerSeries ℤ (ZMod (2 ^ n)) (PowerSeries.map (PadicInt.toZModPow n) a) *
        HahnSeries.single (-(j : ℤ)) 1 := by
  rw [map_mul, iotaTwo_algebraMap, iotaTwo_tInvTwo, map_mul, map_pow,
    ← ZInQ.Manuscript.RC.Determinant.algebraMap_eq_lamToO,
    ZInQ.Manuscript.RC.Determinant.proj_algebraMap, ZInQ.Manuscript.RC.Determinant.proj_tInv,
    HahnSeries.single_pow, one_pow]
  congr 2
  simp

/-- Every Laurent series modulo `2ⁿ` is `ofPowerSeries q · t^{-j}`. -/
theorem laurent_eq_ofPowerSeries_mul (n : ℕ) (L : LaurentSeries (ZMod (2 ^ n))) :
    ∃ (q : PowerSeries (ZMod (2 ^ n))) (j : ℕ),
      L = HahnSeries.ofPowerSeries ℤ (ZMod (2 ^ n)) q * HahnSeries.single (-(j : ℤ)) 1 := by
  refine ⟨PowerSeries.X ^ ((L.order + ((-L.order).toNat : ℤ)).toNat) * L.powerSeriesPart,
    (-L.order).toNat, ?_⟩
  have hnn : 0 ≤ L.order + ((-L.order).toNat : ℤ) := by omega
  have hpart := LaurentSeries.ofPowerSeries_powerSeriesPart L
  rw [map_mul, hpart, HahnSeries.ofPowerSeries_X_pow, Int.toNat_of_nonneg hnn]
  have key : HahnSeries.single (L.order + ((-L.order).toNat : ℤ)) (1 : ZMod (2 ^ n)) *
      (HahnSeries.single (-L.order) 1 * L) * HahnSeries.single (-((-L.order).toNat : ℤ)) 1 =
      (HahnSeries.single (L.order + ((-L.order).toNat : ℤ)) (1 : ZMod (2 ^ n)) *
        HahnSeries.single (-L.order) 1 * HahnSeries.single (-((-L.order).toNat : ℤ)) 1) * L := by
    ring
  rw [key, HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, one_mul]
  have h0 : L.order + ((-L.order).toNat : ℤ) + -L.order + -((-L.order).toNat : ℤ) = 0 := by ring
  rw [h0, HahnSeries.single_zero_one, one_mul]

theorem dense_OO (n : ℕ) (y : OO) :
    ∃ r : LambdaTwo, y - iotaTwo r ∈ Ideal.span {(2 : OO)} ^ n := by
  obtain ⟨q, j, hq⟩ := laurent_eq_ofPowerSeries_mul n (proj n y)
  obtain ⟨a, ha⟩ := PowerSeries.map_surjective (PadicInt.toZModPow n)
    (ZMod.ringHom_surjective _) q
  refine ⟨algebraMap Lambda LambdaTwo a * tInvTwo j, ?_⟩
  rw [Ideal.span_singleton_pow, ← ZInQ.Manuscript.RC.Determinant.ker_proj, RingHom.mem_ker,
    map_sub, proj_iotaTwo_lift, ha, ← hq, sub_self]

/-! ### The isomorphism -/

theorem adicDense_OHat_OO :
    AdicDense (algebraMap LambdaTwo OHat) iotaTwo (IsLocalRing.maximalIdeal OHat)
      (Ideal.span {(2 : OO)}) where
  dense := dense_OHat
  transfer n r hr := by
    rw [maximalIdeal_OHat_pow] at hr
    have h := mem_span_two_pow_of_map (algebraMap LambdaTwo OHat) not_isUnit_algebraMap_two_OHat
      algebraMap_two_OHat_ne_zero n r hr
    rw [Ideal.span_singleton_pow]
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp h
    rw [map_mul, map_pow, iotaTwo_two]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem adicDense_OO_OHat :
    AdicDense iotaTwo (algebraMap LambdaTwo OHat) (Ideal.span {(2 : OO)})
      (IsLocalRing.maximalIdeal OHat) where
  dense := dense_OO
  transfer n r hr := by
    rw [Ideal.span_singleton_pow] at hr
    have h := mem_span_two_pow_of_map iotaTwo (by rw [iotaTwo_two]; exact not_isUnit_two_OO)
      (by rw [iotaTwo_two]; exact fun h =>
        ZInQ.Manuscript.RC.Determinant.two_pow_ne_zero_OO 1 (by rw [pow_one]; exact h)) n r
      (by rw [iotaTwo_two]; exact hr)
    rw [maximalIdeal_OHat_pow]
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp h
    rw [map_mul, map_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

/-- **`𝒪`: the valuation ring of `KHat` is `OO`.** -/
def oHatEquivOO : OHat ≃+* OO :=
  letI : IsAdicComplete (IsLocalRing.maximalIdeal OHat) OHat :=
    HeightOneSpectrum.isAdicComplete_adicCompletionIntegers twoPlace
  adicLimEquiv adicDense_OHat_OO adicDense_OO_OHat

theorem oHatEquivOO_algebraMap (r : LambdaTwo) :
    oHatEquivOO (algebraMap LambdaTwo OHat r) = iotaTwo r :=
  letI : IsAdicComplete (IsLocalRing.maximalIdeal OHat) OHat :=
    HeightOneSpectrum.isAdicComplete_adicCompletionIntegers twoPlace
  adicLimEquiv_apply_fS adicDense_OHat_OO adicDense_OO_OHat r

/-- The same, on the subring `OAt2` (definitionally `OHat`). -/
def oAt2EquivOO : OAt2 ≃+* OO := oHatEquivOO

/-- **`Frac 𝒪`: `KHat` is `Frac OO`.** -/
def kHatEquivFracOO : KHat ≃+* FractionRing OO :=
  IsFractionRing.ringEquivOfRingEquiv (A := OHat) (K := KHat) (B := OO) (L := FractionRing OO)
    oHatEquivOO

theorem kHatEquivFracOO_coe (x : OHat) :
    kHatEquivFracOO (x : KHat) = algebraMap OO (FractionRing OO) (oHatEquivOO x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (A := OHat) (K := KHat) (B := OO)
    (L := FractionRing OO) oHatEquivOO x

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
