import ZInQKernel.Contrib.OneProof.Marker.GuardedHeight
import ZInQKernel.Contrib.OneProof.Marker.TwoSlopes

/-!
# Guarded multiplication with an existential height constant

An auxiliary point needs only one more row, since two slopes per entry
suffice for genuine triples. Thus the four rows use 24 slope tests. The
guard on the auxiliary point is separate from those tests.
-/

namespace ZInQ.Marker

/-- A true triple supplies a row for every auxiliary index, not just its own. -/
theorem row_of_true (hp : PoleCompleteness) (a b j : ℤ) : Row ![a, b, a * b] j := by
  obtain ⟨D, hd, x, y, hx, hy⟩ := Mult.exists_common_den (iota j 1) (iota j 2)
  refine ⟨D, by positivity, ?_, ?_, ?_⟩
  · simpa only [Entry, Int.cast_natCast] using two_slopes hp a b (D : ℤ)
  · rw [hx]; exact two_slopes hp a b x
  · rw [hy]; exact two_slopes hp a b y

/-- A guard on codes, not on their hidden integer indices. -/
def GuardedProduct (G : (Fin 5 → ℚ) → Prop) (X Y Z : Fin 5 → ℚ) : Prop :=
  ∃ a b c d : ℤ, X = iota a ∧ Y = iota b ∧ Z = iota c ∧ G (iota d) ∧
    (∀ i : Fin 3, Row ![a, b, c] (![a, b, c] i)) ∧ Row ![a, b, c] d

/-- Lower and upper requirements on a guard: it forces a large index,
and it accepts every nonzero multiple of some fixed positive integer. -/
structure Guard (G : (Fin 5 → ℚ) → Prop) (N : ℕ) : Prop where
  large : ∀ d : ℤ, G (iota d) → N ≤ d.natAbs
  multiples : ∃ r : ℤ, 1 ≤ r ∧ ∀ d : ℤ, d ≠ 0 → r ∣ d → G (iota d)

/-- Arithmetic semantics of the four-row construction. No fixed-threshold
height inequality, enumeration of triples or large scalar map is used. -/
theorem product_iff {K : ℕ} (hk : 1 ≤ K) (he : Estimate K) (hp : PoleCompleteness)
    {G : (Fin 5 → ℚ) → Prop} (hg : Guard G (2 * (48 * K) ^ 13 + 2))
    (X Y Z : Fin 5 → ℚ) : GuardedProduct G X Y Z ↔
      ∃ a b : ℤ, X = iota a ∧ Y = iota b ∧ Z = iota (a * b) := by
  constructor
  · rintro ⟨a, b, c, d, rfl, rfl, rfl, hgd, hrows, hd⟩
    have eq : a * b = c := true_of_large_row hk he ![a, b, c] d hrows hd (hg.large d hgd)
    exact ⟨a, b, rfl, rfl, by rw [eq]⟩
  · rintro ⟨a, b, rfl, rfl, rfl⟩
    obtain ⟨r, hr, hm⟩ := hg.multiples
    exact ⟨a, b, a * b, r, rfl, rfl, rfl, hm r (by omega) (dvd_refl r),
      fun _ => row_of_true hp a b _, row_of_true hp a b _⟩

end ZInQ.Marker

#print axioms ZInQ.Marker.row_of_true
#print axioms ZInQ.Marker.product_iff
