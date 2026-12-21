/-
Copyright (c) 2025 Antoine Chambert-Loir. All rights reserved.
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antoine Chambert-Loir, Xavier Roblot
-/
import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Quadratic algebras over `ℤ`, for the Mathlib that openai/math pins

For `a b : ℤ`, `QuadraticAlgebra ℤ a b` is an order in `QuadraticAlgebra ℚ a b`, and
`QuadraticAlgebra ℚ a b` is its fraction ring. The kernel uses this for `ℤ[√2] ⊆ ℚ(√2)`
(`ZInQKernel/Model/Field/Basic.lean`), from Mathlib v4.35.0. The Mathlib revision that openai/math pins
is older and does not have it, so the declarations are copied here, with their names.

Copied from Mathlib v4.35.0 (Apache License 2.0; the header above joins the headers of the three files: the
first is Antoine Chambert-Loir's, the other two are Xavier Roblot's):

* from `Mathlib/Algebra/QuadraticAlgebra/Basic.lean`, the sections `mapRingHom` and `baseChange`;
* from `Mathlib/Algebra/QuadraticAlgebra/Discriminant.lean`, `discr_algebraMap` and `discr_intCast`;
* `Mathlib/Algebra/QuadraticAlgebra/Int.lean`.

Modified for this repository: the three sources are in one file that is not a `module`; the theorem
`QuadraticAlgebra.Int.isDomain_iff` is left out, and the instance `IsDomain (QuadraticAlgebra ℤ a b)`,
which Mathlib derives from it, is proved from the injection into the field `QuadraticAlgebra ℚ a b`.
-/

namespace QuadraticAlgebra

section mapRingHom

variable {R S T : Type*}

section CommSemiring

variable [CommSemiring R] [CommSemiring S] (f : R →+* S) (a b : R)

/-- The ring homomorphism between quadratic algebras induced by a ring homomorphism `f : R →+* S`,
sending `ω` to `ω`. -/
@[simps!]
def mapRingHom : QuadraticAlgebra R a b →+* QuadraticAlgebra S (f a) (f b) where
  toFun z := ⟨f z.re, f z.im⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

@[simp]
theorem mapRingHom_omega : mapRingHom f a b ω = ω := by
  ext <;> simp

theorem mapRingHom_injective (hf : Function.Injective f) :
    Function.Injective (mapRingHom f a b) := fun _ _ h ↦ by
  ext
  · exact hf (congr_arg re h)
  · exact hf (congr_arg im h)

theorem mapRingHom_surjective (hf : Function.Surjective f) :
    Function.Surjective (mapRingHom f a b) := fun z ↦ by
  obtain ⟨x, hx⟩ := hf z.re
  obtain ⟨y, hy⟩ := hf z.im
  exact ⟨⟨x, y⟩, by ext <;> simp [hx, hy]⟩

@[simp]
theorem mapRingHom_id : mapRingHom (.id R) a b = .id (QuadraticAlgebra R a b) := rfl

theorem mapRingHom_comp [CommSemiring T] (g : S →+* T) :
    (mapRingHom g (f a) (f b)).comp (mapRingHom f a b) = mapRingHom (g.comp f) a b := rfl

end CommSemiring

section CommRing

variable [CommRing R] [CommRing S] (f : R →+* S) (a b : R) (x : QuadraticAlgebra R a b)

@[simp]
theorem norm_mapRingHom : norm (mapRingHom f a b x) = f (norm x) := by
  simp [norm_def]

@[simp]
theorem trace_mapRingHom : trace (mapRingHom f a b x) = f (trace x) := by
  simp [trace_def, map_ofNat]

@[simp]
theorem mapRingHom_star : mapRingHom f a b (star x) = star (mapRingHom f a b x) := by
  ext <;> simp

end CommRing

end mapRingHom

section baseChange

variable {R : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] (a b : R)

/-- The `R`-algebra homomorphism between quadratic algebras induced by the base change `R → S`,
sending `ω` to `ω`. -/
def baseChange :
    QuadraticAlgebra R a b →ₐ[R] QuadraticAlgebra S (algebraMap R S a) (algebraMap R S b) :=
  { mapRingHom (algebraMap R S) a b with
    commutes' _ := by ext <;> simp [Algebra.algebraMap_eq_smul_one] }

@[simp]
theorem coe_baseChange :
    baseChange S a b = mapRingHom (algebraMap R S) a b := rfl

/-- The `QuadraticAlgebra R a b`-algebra structure on the base change of `QuadraticAlgebra R a b`
along `R → S`. This is not an instance, since for `R = S` it clashes with `Algebra.id`. -/
@[instance_reducible]
def algebra : Algebra (QuadraticAlgebra R a b)
    (QuadraticAlgebra S (algebraMap R S a) (algebraMap R S b)) :=
  (mapRingHom (algebraMap R S) a b).toAlgebra

theorem baseChange_injective [FaithfulSMul R S] :
    Function.Injective (baseChange S a b) :=
  mapRingHom_injective _ a b (FaithfulSMul.algebraMap_injective R S)

end baseChange

section discr

variable {R : Type*}

/-- The discriminant commutes with a base change `R → S`. -/
@[simp]
theorem discr_algebraMap {S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] (a b : R) :
    discr (algebraMap R S a) (algebraMap R S b) = algebraMap R S (discr a b) := by
  simp [discr_def, map_ofNat]

/-- The discriminant commutes with the coercion from `ℤ`. -/
theorem discr_intCast [CommRing R] (a b : ℤ) : discr (a : R) (b : R) = discr a b := by
  simp [discr_def]

end discr

open Algebra

namespace Int

variable {a b : ℤ}

noncomputable instance : Algebra (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) :=
  QuadraticAlgebra.algebra ℚ a b

instance : IsScalarTower ℤ (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) :=
  .of_algHom (baseChange ℚ a b)

@[simp]
theorem re_algebraMap (x : QuadraticAlgebra ℤ a b) :
    (algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) x).re = x.re := rfl

@[simp]
theorem im_algebraMap (x : QuadraticAlgebra ℤ a b) :
    (algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) x).im = x.im := rfl

@[simp]
theorem norm_algebraMap_eq (x : QuadraticAlgebra ℤ a b) :
    norm (algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) x) = norm x :=
  norm_mapRingHom (algebraMap ℤ ℚ) a b x

@[simp]
theorem trace_algebraMap_eq (x : QuadraticAlgebra ℤ a b) :
    trace (algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) x) = trace x :=
  trace_mapRingHom (algebraMap ℤ ℚ) a b x

instance : FaithfulSMul (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr <| baseChange_injective ℚ _ _

open scoped nonZeroDivisors

theorem exists_nat_smul_mem (z : QuadraticAlgebra ℚ a b) :
    ∃ n : ℕ, 0 < n ∧
      n • z ∈ Set.range (algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b)) := by
  obtain ⟨n, hn, x, y, hx, hy⟩ : ∃ n : ℕ, 0 < n ∧ ∃ x y : ℤ, n * z.re = x ∧ n * z.im = y :=
    ⟨z.re.den * z.im.den, by positivity, z.im.den * z.re.num, z.re.den * z.im.num,
      by push_cast; grind [← Rat.mul_den_eq_num]⟩
  refine ⟨n, hn, x • 1 + y • ω, ?_⟩
  ext <;> simp [hx, hy]

/-- `QuadraticAlgebra ℚ a b` is the localization of the order `QuadraticAlgebra ℤ a b` at the
nonzero integers. -/
noncomputable instance :
    IsLocalization (algebraMapSubmonoid (QuadraticAlgebra ℤ a b) ℤ⁰)
      (QuadraticAlgebra ℚ a b) := by
  refine ⟨fun ⟨y, ⟨x, hx, hy⟩⟩ ↦ ?_, fun x ↦ ?_, fun h ↦ ⟨1, by simpa using h⟩⟩
  · dsimp only
    rw [← hy, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply ℤ ℚ]
    exact IsUnit.map _ <| by simpa [isUnit_iff_ne_zero] using hx
  · obtain ⟨n, hn, ⟨w, hw⟩⟩ := exists_nat_smul_mem x
    exact ⟨⟨w, n, ⟨n, by simpa using hn.ne', rfl⟩⟩, by simp [hw, mul_comm]⟩

instance : IsFractionRing (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b) := by
  refine IsLocalization.of_le (algebraMapSubmonoid (QuadraticAlgebra ℤ a b) ℤ⁰) _ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact norm_mem_nonZeroDivisors_iff.mp <| by simpa using hx
  · intro x hx
    rwa [isUnit_iff_norm_isUnit, isUnit_iff_ne_zero, norm_algebraMap_eq, Int.cast_ne_zero,
      ← mem_nonZeroDivisors_iff_ne_zero, norm_mem_nonZeroDivisors_iff]

instance [Fact (¬ IsSquare (discr a b))] : IsDomain (QuadraticAlgebra ℤ a b) :=
  haveI : Fact (¬ IsSquare (discr (a : ℚ) (b : ℚ))) :=
    ⟨by rw [discr_intCast, Rat.isSquare_intCast_iff]; exact Fact.out⟩
  Function.Injective.isDomain (algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ a b))
    (FaithfulSMul.algebraMap_injective _ _)

end Int

end QuadraticAlgebra
