import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClassStart
import ZInQKernel.Contrib.OneProof.RC.Central.Coordinate

/-!
# hPc-B, B1(i): the central specialization of a start coordinate is rational

Manuscript `diophantine_zq.tex`, the coordinate of `[z] ⊗ [λ]` (tex 3877–3892), its central
specialization (tex 3924–3985, 4363–4369), and regularity at `(t)` (tex 4928–4934, 4976–4993).

The central value of a coordinate is read at the prime `(t)` of `Λ = ℤ₂[[t]]`: the residue map of
the local ring `Λ_(t)` is `t ↦ 0` followed by `ℤ₂ ⊆ ℚ₂` (`rho0`). Over `Λ_(t)`, a square
two-term model with nonzero central adjugate (central dimensions `(1, 1)`) has an integral
coordinate whose centre is the coordinate of the central tensor (main's `coord_specializes`), and
the centre of any `t`-expansion of the generic coordinate is that value (`central_of_expansion`).
So the central value of a start coordinate is the coordinate of the central specialization of its
start stage at `(t)`, over `ℚ₂`.

* `tIdeal`, `tIdeal_height` (PROVED): `(t)` is a height-one prime of `Λ`;
* `cen0`, `rho0`, `rho0_mk'`, `rho0_maximal` (definitions, PROVED);
* **`central_of_expansion`** (PROVED);
* **`central_coord_of_stage`** (PROVED): for a two-term stage over `Λ_(t)` with nonzero central
  adjugate, the centre of every `t`-expansion of its coordinate is the coordinate of the central
  tensor.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.HPcB

open Matrix
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Wiring (IsTExpansion lamIncl)
open ZInQ.Manuscript.RC (central)
open ZInQ.Manuscript.RC.Central (IsClassFunctionalCoord coord_specializes)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (TwoTermStage toFracAt toFracAt_injective)

/-- **The prime `(t)` of `Λ`.** Definition. -/
abbrev tIdeal : Ideal Lambda := Ideal.span {PowerSeries.X}

/-- `(t)` is prime (a local instance: no new global instances). -/
theorem tIdeal_isPrime : tIdeal.IsPrime := PowerSeries.span_X_isPrime

attribute [local instance] tIdeal_isPrime

/-- **`(t)` has height one** (Krull's principal ideal theorem; `(t) ≠ 0` in the domain `Λ`).
PROVED. -/
theorem tIdeal_height : tIdeal.height = 1 := by
  have h1 : tIdeal.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes tIdeal tIdeal
      (by rw [Ideal.minimalPrimes_eq_subsingleton_self]; rfl)
  have h0 : tIdeal.height ≠ 0 := by
    rw [Ne, Ideal.height_eq_zero_iff]
    intro h
    have hle : tIdeal ≤ ⊥ := h.2 ⟨inferInstance, le_refl _⟩ bot_le
    have hX : (PowerSeries.X : Lambda) ∈ (⊥ : Ideal Lambda) :=
      hle (Ideal.subset_span (Set.mem_singleton _))
    exact PowerSeries.X_ne_zero ((Submodule.mem_bot _).1 hX)
  exact le_antisymm h1 (Order.one_le_iff_ne_zero.mpr h0)

/-- **The central evaluation of `Λ`**: `t ↦ 0`, then `ℤ₂ ⊆ ℚ₂`. Definition. -/
def cen0 : Lambda →+* ℚ_[2] := PadicInt.Coe.ringHom.comp PowerSeries.constantCoeff

/-- An element of `Λ` outside `(t)` has nonzero central value. PROVED. -/
theorem cen0_ne_zero {s : Lambda} (hs : s ∉ tIdeal) : cen0 s ≠ 0 := by
  intro h
  apply hs
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have h' : ((PowerSeries.constantCoeff s : ℤ_[2]) : ℚ_[2]) = 0 := h
  exact PadicInt.coe_eq_zero.1 h'

/-- **The central evaluation of `Λ_(t)`**: the residue map of `Λ_(t)`, read in `ℚ₂`.
Definition. -/
def rho0 : Localization.AtPrime tIdeal →+* ℚ_[2] :=
  IsLocalization.lift (M := tIdeal.primeCompl) (S := Localization.AtPrime tIdeal)
    (g := cen0) fun s => isUnit_iff_ne_zero.mpr (cen0_ne_zero s.2)

/-- `rho0` on fractions. PROVED. -/
theorem rho0_mk' (a : Lambda) (s : tIdeal.primeCompl) :
    rho0 (IsLocalization.mk' (Localization.AtPrime tIdeal) a s) = cen0 a * (cen0 s)⁻¹ := by
  have h := IsLocalization.lift_mk'_spec (M := tIdeal.primeCompl)
    (S := Localization.AtPrime tIdeal) (g := cen0)
    (fun s => isUnit_iff_ne_zero.mpr (cen0_ne_zero s.2)) a (cen0 a * (cen0 s)⁻¹) s
  exact h.2 (by
    rw [mul_comm (cen0 a), ← mul_assoc, mul_inv_cancel₀ (cen0_ne_zero s.2), one_mul])

/-- **`rho0` kills the maximal ideal of `Λ_(t)`.** PROVED. -/
theorem rho0_maximal (x : Localization.AtPrime tIdeal)
    (hx : x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime tIdeal)) : rho0 x = 0 := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective tIdeal.primeCompl x
  have ha : a ∈ tIdeal := (IsLocalization.AtPrime.mk'_mem_maximal_iff
    (Localization.AtPrime tIdeal) tIdeal a s (Localization.AtPrime.isLocalRing tIdeal)).mp hx
  rw [rho0_mk']
  have h0 : cen0 a = 0 := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at ha
    change ((PowerSeries.constantCoeff a : ℤ_[2]) : ℚ_[2]) = 0
    rw [ha]
    rfl
  rw [h0, zero_mul]

/-- **The centre of a `t`-expansion is the central value** of an element of `Λ_(t)`. PROVED. -/
theorem central_of_expansion {u₀ : Localization.AtPrime tIdeal} {U : PowerSeries ℚ_[2]}
    (hU : IsTExpansion (toFracAt tIdeal u₀) U) : central U = rho0 u₀ := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective tIdeal.primeCompl u₀
  have hs0 : PowerSeries.constantCoeff (lamIncl (s : Lambda)) ≠ 0 := by
    change ((PowerSeries.constantCoeff (s : Lambda) : ℤ_[2]) : ℚ_[2]) ≠ 0
    exact cen0_ne_zero s.2
  have hinv : (lamIncl (s : Lambda))⁻¹ * lamIncl (s : Lambda) = 1 :=
    PowerSeries.inv_mul_cancel _ hs0
  have hgen : toFracAt tIdeal (IsLocalization.mk' (Localization.AtPrime tIdeal) a s) *
      algebraMap Lambda (FractionRing Lambda) (s : Lambda) =
        algebraMap Lambda (FractionRing Lambda) a := by
    have h := congrArg (toFracAt tIdeal)
      (IsLocalization.mk'_spec (Localization.AtPrime tIdeal) a s)
    have hc : ∀ y : Lambda, toFracAt tIdeal (algebraMap Lambda (Localization.AtPrime tIdeal) y) =
        algebraMap Lambda (FractionRing Lambda) y := fun y =>
      (Localization.mapToFractionRing (FractionRing Lambda) tIdeal.primeCompl
        (Localization.AtPrime tIdeal) (Ideal.primeCompl_le_nonZeroDivisors tIdeal)).commutes y
    rw [map_mul, hc, hc] at h
    exact h
  have hU'e : IsTExpansion (toFracAt tIdeal (IsLocalization.mk' (Localization.AtPrime tIdeal) a s))
      (lamIncl a * (lamIncl (s : Lambda))⁻¹) :=
    ⟨a, s, nonZeroDivisors.ne_zero (Ideal.primeCompl_le_nonZeroDivisors _ s.2), hgen,
      by rw [mul_assoc, hinv, mul_one]⟩
  rw [hU.unique_right hU'e, rho0_mk']
  change PowerSeries.coeff 0 (lamIncl a * (lamIncl (s : Lambda))⁻¹) = _
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv]
  rfl

/-- **The centre of every `t`-expansion of the coordinate of a two-term stage over `Λ_(t)` with
nonzero central adjugate is the coordinate of the central tensor** (tex 4363–4369, 3924–3985):
the central specialization is rational. PROVED. -/
theorem central_coord_of_stage (S : TwoTermStage (toFracAt tIdeal))
    (hres : (S.D.map rho0).adjugate ≠ 0) (U : PowerSeries ℚ_[2]) (hU : IsTExpansion S.u U) :
    IsClassFunctionalCoord (S.D.map rho0) (fun i => rho0 (S.z i)) (fun i => rho0 (S.w i))
      (central U) := by
  obtain ⟨u₀, hu₀, hcoord⟩ := coord_specializes (toFracAt tIdeal) (toFracAt_injective tIdeal)
    rho0 rho0_maximal S.D S.z S.w S.u S.hu hres
  rw [← hu₀] at hU
  rw [central_of_expansion hU]
  exact hcoord

section Start

open ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)
open ZInQ.Contrib.OneProof.MsProp96 (fcMap)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun

variable {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
  [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
  (X : FourCx Lambda ι0 ι1 ι2 ι3) (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ ι3 ⊕ Unit)
  (z : ι1 → Lambda) (hz : X.d1 *ᵥ z = 0) (lamP : ι2 → Localization.AtPrime tIdeal)
  (hlamP : lamP ᵥ* (fcMap X (algebraMap Lambda (Localization.AtPrime tIdeal))).d1 = 0)

/-- **The centre of the start coordinate of a limit model is the coordinate of the central
specialization of its start stage at `(t)`** (tex 3924–3985, 4928–4934, 4976–4993), when that
stage has nonzero central adjugate: the start coordinate `uprimAt` at `R = Λ_(t)`, read through
main's start stage `startStageAt`. PROVED. -/
theorem central_coord_uprimAt (m : ℕ) (h1 : Fintype.card ι1 = Fintype.card ι0 + (m + 1))
    (h2 : Fintype.card ι2 = Fintype.card ι3 + (m + 1))
    (hne : uprimAt X σ z hz (Localization.AtPrime tIdeal) (FractionRing Lambda) lamP hlamP ≠ 0)
    (hres : ((startStageAt tIdeal X σ z hz lamP hlamP tIdeal_height m h1 h2 hne).D.map
      rho0).adjugate ≠ 0)
    (U : PowerSeries ℚ_[2])
    (hU : IsTExpansion (uprimAt X σ z hz (Localization.AtPrime tIdeal) (FractionRing Lambda)
      lamP hlamP) U) :
    IsClassFunctionalCoord
      ((startStageAt tIdeal X σ z hz lamP hlamP tIdeal_height m h1 h2 hne).D.map rho0)
      (fun i => rho0 ((startStageAt tIdeal X σ z hz lamP hlamP tIdeal_height m h1 h2 hne).z i))
      (fun i => rho0 ((startStageAt tIdeal X σ z hz lamP hlamP tIdeal_height m h1 h2 hne).w i))
      (central U) :=
  central_coord_of_stage _ hres U (by
    rw [startStageAt_u tIdeal X σ z hz lamP hlamP tIdeal_height m h1 h2 hne]
    exact hU)

end Start

end ZInQ.Contrib.OneProof.HPcB
