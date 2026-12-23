import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Connected.TotallyDisconnected
import ZInQKernel.Target

namespace ZInQ.Mazur

/-- The rational points of the affine algebraic set over `ℚ` cut out by the polynomials in `S`,
as points of `ℝⁿ`. -/
def rationalPoints {n : ℕ} (S : Finset (MvPolynomial (Fin n) ℚ)) : Set (Fin n → ℝ) :=
  {x | ∃ y : Fin n → ℚ, (∀ p ∈ S, MvPolynomial.eval y p = 0) ∧ ∀ i, (y i : ℝ) = x i}

/-- **Mazur's conjecture** on the topology of rational points, for affine algebraic sets over `ℚ`:
the closure of the rational points has only finitely many connected components. As `V(ℝ)` is closed
in `ℝⁿ`, this closure is the closure of `V(ℚ)` in `V(ℝ)`. -/
def MazurConjecture : Prop :=
  ∀ (n : ℕ) (S : Finset (MvPolynomial (Fin n) ℚ)),
    Finite (ConnectedComponents (closure (rationalPoints S)))

open MvPolynomial

/-- **Mazur's conjecture is false**, given a Diophantine definition of `ℤ` in `ℚ`. Let the rational
zeros of `P` project onto `ℤ`. The first coordinate takes integer values on their closure in
`ℝⁿ⁺¹`, because `ℤ` is closed in `ℝ`, so it is a continuous map to the discrete space `ℤ`. It is
constant on each connected component and takes every integer value, so there are infinitely many
components. -/
theorem conjecture_false_of_headline (h : ZInQ.Headline) : ¬ MazurConjecture := by
  intro hM
  obtain ⟨n, P, hP⟩ := h
  let S : Finset (MvPolynomial (Fin (n + 1)) ℚ) := {P.map (Int.castRingHom ℚ)}
  have hS : ∀ y : Fin (n + 1) → ℚ,
      (∀ p ∈ S, eval y p = 0) ↔ eval₂ (Int.castRingHom ℚ) y P = 0 := by
    intro y
    simp [S, eval_map]
  -- The first coordinate of a rational point is an integer.
  have hint : ∀ x ∈ rationalPoints S, x 0 ∈ Set.range ((↑) : ℤ → ℝ) := by
    rintro x ⟨y, hy, hxy⟩
    have h0 : ∃ w : Fin n → ℚ, eval₂ (Int.castRingHom ℚ) (Fin.cons (y 0) w) P = 0 :=
      ⟨Fin.tail y, by rw [Fin.cons_self_tail]; exact (hS y).1 hy⟩
    obtain ⟨z, hz⟩ := (hP (y 0)).1 h0
    exact ⟨z, by rw [← hxy 0, ← hz, Rat.cast_intCast]⟩
  -- Every integer is the first coordinate of a rational point.
  have hall : ∀ k : ℤ, ∃ x ∈ rationalPoints S, x 0 = k := by
    intro k
    obtain ⟨w, hw⟩ := (hP k).2 ⟨k, rfl⟩
    refine ⟨fun i => ((Fin.cons (k : ℚ) w : Fin (n + 1) → ℚ) i : ℝ),
      ⟨Fin.cons (k : ℚ) w, (hS _).2 hw, fun i => rfl⟩, ?_⟩
    simp
  -- The same holds on the closure, since `ℤ` is closed in `ℝ`.
  have hclos : ∀ x ∈ closure (rationalPoints S), x 0 ∈ Set.range ((↑) : ℤ → ℝ) := by
    let Z : Set (Fin (n + 1) → ℝ) := (fun x => x 0) ⁻¹' Set.range ((↑) : ℤ → ℝ)
    have hZ : IsClosed Z :=
      Int.isClosedEmbedding_coe_real.isClosed_range.preimage (continuous_apply 0)
    exact fun x hx => closure_minimal (s := rationalPoints S) (t := Z) hint hZ hx
  -- The integer first coordinate is a continuous map from the closure to `ℤ`.
  let f : closure (rationalPoints S) → ℤ := fun x => (hclos x.1 x.2).choose
  have hf : ∀ x, ((f x : ℤ) : ℝ) = x.1 0 := fun x => (hclos x.1 x.2).choose_spec
  have hfc : Continuous f := by
    rw [Int.isClosedEmbedding_coe_real.continuous_iff]
    have hcomp : ((↑) : ℤ → ℝ) ∘ f = fun x => x.1 0 := funext hf
    rw [hcomp]
    exact (continuous_apply 0).comp continuous_subtype_val
  -- It factors through the connected components and takes every integer value.
  have hsurj : Function.Surjective hfc.connectedComponentsLift := by
    intro k
    obtain ⟨x, hx, hx0⟩ := hall k
    refine ⟨ConnectedComponents.mk ⟨x, subset_closure hx⟩, ?_⟩
    rw [hfc.connectedComponentsLift_apply_coe]
    exact_mod_cast (hf ⟨x, subset_closure hx⟩).trans hx0
  have := hM (n + 1) S
  have : Finite ℤ := Finite.of_surjective _ hsurj
  exact not_finite ℤ

end ZInQ.Mazur
