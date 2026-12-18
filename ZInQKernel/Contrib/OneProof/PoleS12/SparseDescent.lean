import ZInQKernel.Contrib.OneProof.PoleS12.PrimeProgression
import ZInQKernel.Contrib.OneProof.PoleS12.PrimaryObstruction

/-!
# A sparse-exception criterion for pole completeness

A single failure of pole completeness forces a fixed pair of squareclasses
for which *every* simultaneous realization has an obstructed member. Prime
extension then forces divergence of the exceptional reciprocal sum on at
least one of two layers at every translate. The converse implication below
uses only summability on suitably chosen pairs of layers. It does not assert
that the exceptional sets are sparse.
-/

namespace ZInQ.Manuscript.PoleS12.PrimeExtension

open PoleRC SelmerTwoPower

/-- A common forward shift into two layers on which the exceptional set
has finite reciprocal mass. In particular this holds if all sufficiently
high layers separately have finite reciprocal mass. -/
def SparseLayers (S : Set ℕ) : Prop :=
  ∀ i j : ℕ, ∃ t : ℕ, Thin (layer S (i + t + 1)) ∧ Thin (layer S (j + t + 1))

theorem sparseLayers_of_tail {S : Set ℕ} (b : ℕ) (h : ∀ k ≥ b, Thin (layer S k)) :
    SparseLayers S :=
  fun i j => ⟨b, h _ (by omega), h _ (by omega)⟩

/-- Local classes on both sides of a pair are global unless one parameter
is in the elementary exceptional set. -/
private theorem pair_points {β θ n : ℕ} (h : Pair β θ n) (hn : ¬ Defect n)
    (hnt : ¬ Defect (n * θ)) : LocM ℚ n (β : ℤ) 1 ∧ LocM ℚ (n * θ : ℕ) (β : ℤ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h.count
  exact ⟨by_contra fun hf => hn (defect_of_failure h.pos (Squarefree.of_mul_left h.sf)
    h.mod12 h1 h2 hf), by_contra fun hf => hnt (defect_of_failure
      (Nat.pos_of_ne_zero h.sf.ne_zero) h.sf h.second_mod h3 h4 hf)⟩

/-- Failure at one rational input propagates to every realization for the
same β and θ, not just the first pair supplied by the matrix construction. -/
theorem obstruction_of_not_pole (hfail : ¬ ZInQ.PoleCompleteness) :
    ∃ β θ n : ℕ, Pair β θ n ∧ ∀ m : ℕ, Pair β θ m → Defect m ∨ Defect (m * θ) := by
  classical
  unfold ZInQ.PoleCompleteness at hfail
  push Not at hfail
  obtain ⟨B, hden, hpos, hlt, hS0, hf⟩ := hfail
  obtain ⟨b, β, θ, s, c, hb, hs, hc, hβsf, hθsf, hβ24, hθ24, hcop, hβsq, hθsq, hA⟩ :=
    bookkeeping B hden hpos hlt hS0
  obtain ⟨n, hn, hnθ, hn12, hd, hMn, hMnθ⟩ :=
    matrixRealization β θ hβsf hθsf hβ24 hθ24 hcop hβsq hθsq
  refine ⟨β, θ, n, ⟨hn, hnθ, hn12, hd, hMn, hMnθ, hθ24, hβ24⟩, fun m hm => ?_⟩
  by_contra! hbad
  apply hf
  obtain ⟨h1, h2⟩ := pair_points hm hbad.1 hbad.2
  have hβnsq := not_isSquare_of_mod_three (β := β) (by omega)
  have hθpos : 0 < θ := by omega
  obtain ⟨t₁, y₁, ht₁, hy₁⟩ := point_of_locM (by exact_mod_cast hm.pos) hβnsq h1
  obtain ⟨t₂, y₂, ht₂, hy₂⟩ := point_of_locM (by exact_mod_cast Nat.mul_pos hm.pos hθpos) hβnsq h2
  push_cast at hy₁ hy₂
  let A := (1 - 2 * b 0) * (1 + b 1) * (1 + 2 * b 2) * (1 + 4 * b 3) * (1 + 6 * b 4) *
    (1 + 12 * b 5) * B
  obtain ⟨hAβ, hHθ⟩ := hA A rfl
  have hβ0 : (β : ℚ) ≠ 0 := by exact_mod_cast hβsf.ne_zero
  obtain ⟨e, z, r₁, r₂, w, he, hr₁, hr₂⟩ := witnesses_of_points (A := A) (H := A * (A - B ^ 2))
    hs hc (by exact_mod_cast hm.pos.ne') (by exact_mod_cast hθpos.ne') hβ0 hAβ hHθ ht₁ ht₂ hy₁ hy₂
  refine ⟨b, e, z, r₁, r₂, w, polePoly_eq_zero_of B b e z r₁ r₂ w hb ?_⟩
  intro A' H' hA' hH'
  subst hA' hH'
  exact ⟨he, hr₁, hr₂⟩

/-- For a failed input, either the first or the second family carries a
divergent sum of reciprocals on each pair of translated layers. -/
theorem divergence_of_not_pole (hfail : ¬ ZInQ.PoleCompleteness)
    {S : Set ℕ} (hS : ∀ m, Defect m → m ∈ S) :
    ∃ i j : ℕ, ∀ t : ℕ, ¬ Thin (layer S (i + t + 1)) ∨ ¬ Thin (layer S (j + t + 1)) := by
  obtain ⟨β, θ, n, h, hbad⟩ := obstruction_of_not_pole hfail
  refine ⟨n.primeFactors.card, (n * θ).primeFactors.card, fun t => ?_⟩
  by_contra! hthin
  obtain ⟨m, hm, hi, hj⟩ := h.iterate t
  obtain ⟨k, hk, hk1, hk2⟩ := hm.avoid (S := S) (by rw [hi]; exact hthin.1)
    (by rw [hj]; exact hthin.2)
  exact (hbad k hk).elim (fun e => hk1 (hS k e)) (fun e => hk2 (hS _ e))

/-- No analytic, modularity, pairing or rank input is required if the
finite-point, two-element-torsion obstruction is sparse on the stated layers. -/
theorem pole_of_sparse_defect (hs : SparseLayers {m | Defect m}) : ZInQ.PoleCompleteness := by
  by_contra hf
  obtain ⟨i, j, hij⟩ := divergence_of_not_pole hf (S := {m | Defect m}) (fun _ h => h)
  obtain ⟨t, h1, h2⟩ := hs i j
  exact (hij t).elim (fun h => h h1) (fun h => h h2)

/-- With Cassels's theorem the only obstructions that need to be controlled
are genuine corank-one twists with primary group exactly `ℚ₂/ℤ₂`. -/
theorem pole_of_sparse_exceptional (hc : CasselsIVThm11Elliptic)
    (hs : SparseLayers {m | Exceptional m}) : ZInQ.PoleCompleteness := by
  by_contra hf
  obtain ⟨i, j, hij⟩ := divergence_of_not_pole hf (S := {m | Exceptional m})
    (fun _ h => h.exceptional hc)
  obtain ⟨t, h1, h2⟩ := hs i j
  exact (hij t).elim (fun h => h h1) (fun h => h h2)

end ZInQ.Manuscript.PoleS12.PrimeExtension

#print axioms ZInQ.Manuscript.PoleS12.PrimeExtension.obstruction_of_not_pole
#print axioms ZInQ.Manuscript.PoleS12.PrimeExtension.divergence_of_not_pole
#print axioms ZInQ.Manuscript.PoleS12.PrimeExtension.pole_of_sparse_defect
#print axioms ZInQ.Manuscript.PoleS12.PrimeExtension.pole_of_sparse_exceptional
