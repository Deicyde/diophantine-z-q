import ZInQKernel.Contrib.OneProof.Ms3StageMaps.StagePin
import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Prints
import ZInQKernel.Contrib.CloudB3RC53.SelmerDuality.SelfInjective

/-!
# The finite setting of the support change at `ℤ₂/2^s`

Manuscript `diophantine_zq.tex`, (5.7c) and the support change at the moving prime
(tex 3483–3496; Nekovář, *Selmer complexes*, Prop. 7.8.8(ii)).

The support change is applied over the coefficient ring `ℤ₂/2^s`. Its finite setting asks for
a finite local ring in which `2` is nilpotent and which is self-injective, and for a finite
support containing the places above `2`, over a totally complex field.

* `rzEquivZMod` (definition): `ℤ₂/2^s ≃ ℤ/2^s`;
* `finite_rz`, `isNilpotent_two_rz`, `injective_rz` (PROVED): finiteness, nilpotence of `2`,
  self-injectivity (through the Frobenius form `x ↦ x/2^s` on `ℤ/2^s`);
* `isLocalRing_rz` (PROVED, `s ≥ 1`): passed explicitly, not as an instance;
* **`nekovarFiniteSetting_rz`** (PROVED);
* `nekovarFiniteSetting_rz_twoPlaces` (PROVED, non-vacuity): the support of the places above `2`
  of any totally complex field, as in the setting at `ℤ/2` on main.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz)
open ZInQ.Manuscript.RC.SelmerComplex (NekovarFiniteSetting)

/-- The kernel of the reduction `ℤ₂ → ℤ/2^s` is the stage ideal. PROVED. -/
theorem twoAdicStage_eq_ker (s : ℕ) :
    twoAdicStage s = RingHom.ker (PadicInt.toZModPow (p := 2) s) := by
  rw [PadicInt.ker_toZModPow]
  change Ideal.span {(2 : ℤ_[2]) ^ s} = Ideal.span {((2 : ℕ) : ℤ_[2]) ^ s}
  norm_num

/-- **`ℤ₂/2^s ≃ ℤ/2^s`.** Definition. -/
def rzEquivZMod (s : ℕ) : Rz s ≃+* ZMod (2 ^ s) :=
  (Ideal.quotEquivOfEq (twoAdicStage_eq_ker s)).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _))

/-- `ℤ₂/2^s` is finite. PROVED. -/
theorem finite_rz (s : ℕ) : Finite (Rz s) :=
  Finite.of_equiv (ZMod (2 ^ s)) (rzEquivZMod s).symm.toEquiv

/-- The map `ℤ → ℚ/ℤ`, `k ↦ k/2^s`. Definition. -/
def circleHom (s : ℕ) : ℤ →+ AddCircle (1 : ℚ) :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).comp
    ((AddMonoidHom.mulRight ((2 : ℚ) ^ s)⁻¹).comp (Int.castAddHom ℚ))

theorem circleHom_apply (s : ℕ) (k : ℤ) :
    circleHom s k = (((k : ℚ) * ((2 : ℚ) ^ s)⁻¹ : ℚ) : AddCircle (1 : ℚ)) :=
  rfl

/-- **The Frobenius form `x ↦ x/2^s` of `ℤ/2^s`**, as a map to `ℚ/ℤ`. Definition. -/
def zmodCircle (s : ℕ) : ZMod (2 ^ s) →+ AddCircle (1 : ℚ) :=
  ZMod.lift (2 ^ s) ⟨circleHom s, by
    change circleHom s ((2 ^ s : ℕ) : ℤ) = 0
    rw [circleHom_apply]
    have e : (((2 ^ s : ℕ) : ℤ) : ℚ) * ((2 : ℚ) ^ s)⁻¹ = 1 := by
      push_cast
      exact mul_inv_cancel₀ (pow_ne_zero s two_ne_zero)
    rw [e]
    exact AddCircle.coe_period (p := (1 : ℚ))⟩

/-- The Frobenius form is injective. PROVED. -/
theorem zmodCircle_injective (s : ℕ) : Function.Injective (zmodCircle s) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [zmodCircle, ZMod.lift_coe, circleHom_apply, AddCircle.coe_eq_zero_iff] at hx
  obtain ⟨n, hn⟩ := hx
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨n, ?_⟩
  have hn' : (k : ℚ) = (n : ℚ) * (2 : ℚ) ^ s := by
    rw [zsmul_eq_mul, mul_one] at hn
    rw [hn, inv_mul_cancel_right₀ (pow_ne_zero s two_ne_zero)]
  exact_mod_cast (by rw [hn']; push_cast; ring : (k : ℚ) = ((2 ^ s : ℕ) : ℚ) * (n : ℚ))

/-- `2` is nilpotent in `ℤ₂/2^s`. PROVED. -/
theorem isNilpotent_two_rz (s : ℕ) : IsNilpotent (2 : Rz s) := by
  refine ⟨s, ?_⟩
  have e : (2 : Rz s) = Ideal.Quotient.mk (twoAdicStage s) 2 := (map_ofNat _ 2).symm
  rw [e, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- **`ℤ₂/2^s` is self-injective**, through the Frobenius form `x ↦ x/2^s` of `ℤ/2^s`.
PROVED. -/
theorem injective_rz (s : ℕ) : Module.Injective (Rz s) (Rz s) := by
  have := finite_rz s
  refine ZInQ.Contrib.CloudB3RC53.SelmerDuality.selfInjective_of_frobeniusForm
    ((zmodCircle s).comp (rzEquivZMod s).toAddMonoidHom) fun a ha => ?_
  have h1 := ha 1
  rw [mul_one] at h1
  apply (rzEquivZMod s).injective
  apply zmodCircle_injective s
  rw [map_zero, map_zero]
  exact h1

/-- **`ℤ₂/2^s` is local** for `s ≥ 1`. PROVED (a proof of the class, passed explicitly). -/
theorem isLocalRing_rz (s : ℕ) (hs : 0 < s) : IsLocalRing (Rz s) := by
  have hne : twoAdicStage s ≠ ⊤ := by
    intro htop
    have hu : IsUnit ((2 : ℤ_[2]) ^ s) := Ideal.span_singleton_eq_top.mp htop
    rw [isUnit_pow_iff hs.ne', PadicInt.isUnit_iff] at hu
    have h2 : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by
      have := PadicInt.norm_p (p := 2)
      norm_num at this ⊢
      exact this
    rw [h2] at hu
    norm_num at hu
  have : Nontrivial (Rz s) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk (twoAdicStage s))
    Ideal.Quotient.mk_surjective

/-- **The finite setting of the support change at `ℤ₂/2^s`** (`s ≥ 1`): over a totally complex
field, for a finite support containing the places above `2`. PROVED. -/
theorem nekovarFiniteSetting_rz {K : Type} [Field K] [NumberField K]
    {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))}
    (s : ℕ) (hs : 0 < s) (hcm : NumberField.IsTotallyComplex K) (hfin : S.Finite)
    (habove : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      2 ∈ v.asIdeal → v ∈ S) :
    @NekovarFiniteSetting K _ S 2 (Rz s) _ (isLocalRing_rz s hs) :=
  @NekovarFiniteSetting.mk K _ S 2 (Rz s) _ (isLocalRing_rz s hs) Nat.prime_two hfin
    (fun v hv => habove v (by exact_mod_cast hv)) (fun _ => hcm) (finite_rz s)
    (by exact_mod_cast isNilpotent_two_rz s) (injective_rz s)

/-- **Non-vacuity**: the setting holds at the support of the places above `2` of any totally
complex field, as the setting at `ℤ/2` on main does. PROVED. -/
theorem nekovarFiniteSetting_rz_twoPlaces (K : Type) [Field K] [NumberField K]
    (hcm : NumberField.IsTotallyComplex K) (s : ℕ) (hs : 0 < s) :
    @NekovarFiniteSetting K _
      {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) | 2 ∈ v.asIdeal} 2
      (Rz s) _ (isLocalRing_rz s hs) :=
  nekovarFiniteSetting_rz s hs hcm
    (ZInQ.Manuscript.RC.SelmerComplex.nekovarFiniteSetting_example K hcm).finite_S
    (fun _ hv => hv)

end ZInQ.Contrib.OneProof.Ms3StageInverse
