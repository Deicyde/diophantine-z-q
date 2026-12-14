import Mathlib

/-!
# Pole completeness (PC) and the pole curve

Theorem 5.2 (`hyp:PC`) of the 11/5 manuscript. The manuscript derives it from the
restricted converse theorem (Theorem 5.3, `hyp:RC`), whose proof occupies Sections 7–9
and Appendices E–G and uses Kato's Euler system, Waldspurger's formula,
Bump–Friedberg–Hoffstein, Nekovář's Selmer complexes and Gross–Zagier–Kolyvagin.
The statement itself concerns the rational solubility of one explicit polynomial.

The kernel carries two pole polynomials, which differ in one constant:

* `PoleCurve.manuscript`: the manuscript's `Q_pole`, with `T₁ = A(A - e)(A + 3e)` and
  `T₂ = A(Az² - eH)(Az² + 3eH)`, so that its two points lie on curves `y² = x(x - ℓ)(x + 3ℓ)`;
* `PoleCurve.congruent`: the Route K polynomial (`docs/research/rv-route-k.md`), with
  `T₁ = A(A - e)(A + e)` and `T₂ = A(Az² - eH)(Az² + eH)`, so that its two points lie on the
  congruent number curves `y² = x(x - ℓ)(x + ℓ)`.

The choice is the instance argument `[PoleCurve]` of `polePoly`, `PoleSoluble` and
`PoleCompleteness`, and of everything the kernel builds from them, up to the main theorem
`ZInQ.exists_bounded_integer_polynomial_defining_integers_of_sixContactMin_poleCompleteness`.
The soundness lemma (Lemma 5.1) holds for both curves (`ZInQ.Mult.pole_obstruction`). The target
statement `ZInQ.FrozenTarget` does not mention the polynomial.

`PoleCurve.manuscript` is the default instance, at low priority: a statement that names no curve
is about the manuscript's polynomial. The Route K files select the other curve with
`attribute [local instance] ZInQ.PoleCurve.congruent`.
-/

namespace ZInQ

open scoped BigOperators

/-- The exceptional primes `S₀ = {2, 3, 5, 7, 13}` of the pole predicate. -/
def poleS0 : Finset ℕ := {2, 3, 5, 7, 13}

/-- **The pole curve**: which family of curves the pole polynomial uses, `y² = x(x - ℓ)(x + ℓ)`
(`congruent`, Route K) or `y² = x(x - ℓ)(x + 3ℓ)` (`manuscript`, the 11/5 manuscript's `Q_pole`).
It is a class so that the choice is carried as an instance argument through the kernel. -/
class inductive PoleCurve where
  /-- The congruent number curves `y² = x(x - ℓ)(x + ℓ)` (Route K). -/
  | congruent
  /-- The manuscript's curves `y² = x(x - ℓ)(x + 3ℓ)`. -/
  | manuscript

attribute [instance low] PoleCurve.manuscript

/-- The pole polynomial `Q_pole` of Section 5, evaluated at the input `B` and its eleven
witnesses `b₀, …, b₅, e, z, r₁, r₂, w`, for the pole curve in force.

For `PoleCurve.manuscript` this is the manuscript's `Q_pole` (lines 976–982):
`T₁ = A(A - e)(A + 3e)` and `T₂ = A(Az² - eH)(Az² + 3eH)`. For `PoleCurve.congruent` the two
factors are `A + e` and `Az² + eH`, so that `(A, r₁)` lies on `y² = x(x - e)(x + e)` and
`(Az², zr₂)` on `y² = x(x - eH)(x + eH)`. See `polePoly_manuscript` and `polePoly_congruent`. -/
def polePoly [κ : PoleCurve] (B : ℚ) (b : Fin 6 → ℚ) (e z r₁ r₂ w : ℚ) : ℚ :=
  let m := (1 - 2 * b 0) * (1 + b 1) * (1 + 2 * b 2) * (1 + 4 * b 3) * (1 + 6 * b 4) *
    (1 + 12 * b 5)
  let A := m * B
  let H := A * (A - B ^ 2)
  let T₁ := match κ with
    | .congruent => A * (A - e) * (A + e)
    | .manuscript => A * (A - e) * (A + 3 * e)
  let T₂ := match κ with
    | .congruent => A * (A * z ^ 2 - e * H) * (A * z ^ 2 + e * H)
    | .manuscript => A * (A * z ^ 2 - e * H) * (A * z ^ 2 + 3 * e * H)
  B * ((∑ i, (b i ^ 2 - b i) ^ 2) + (e * H * z * w - 1) ^ 2 + (r₁ ^ 2 - T₁) ^ 2 +
    (r₂ ^ 2 - T₂) ^ 2)

/-- The pole polynomial of the manuscript's curves, written out. -/
theorem polePoly_manuscript (B : ℚ) (b : Fin 6 → ℚ) (e z r₁ r₂ w : ℚ) :
    @polePoly .manuscript B b e z r₁ r₂ w =
      let m := (1 - 2 * b 0) * (1 + b 1) * (1 + 2 * b 2) * (1 + 4 * b 3) * (1 + 6 * b 4) *
        (1 + 12 * b 5)
      let A := m * B
      let H := A * (A - B ^ 2)
      let T₁ := A * (A - e) * (A + 3 * e)
      let T₂ := A * (A * z ^ 2 - e * H) * (A * z ^ 2 + 3 * e * H)
      B * ((∑ i, (b i ^ 2 - b i) ^ 2) + (e * H * z * w - 1) ^ 2 + (r₁ ^ 2 - T₁) ^ 2 +
        (r₂ ^ 2 - T₂) ^ 2) :=
  rfl

/-- The pole polynomial of the congruent number curves, written out. -/
theorem polePoly_congruent (B : ℚ) (b : Fin 6 → ℚ) (e z r₁ r₂ w : ℚ) :
    @polePoly .congruent B b e z r₁ r₂ w =
      let m := (1 - 2 * b 0) * (1 + b 1) * (1 + 2 * b 2) * (1 + 4 * b 3) * (1 + 6 * b 4) *
        (1 + 12 * b 5)
      let A := m * B
      let H := A * (A - B ^ 2)
      let T₁ := A * (A - e) * (A + e)
      let T₂ := A * (A * z ^ 2 - e * H) * (A * z ^ 2 + e * H)
      B * ((∑ i, (b i ^ 2 - b i) ^ 2) + (e * H * z * w - 1) ^ 2 + (r₁ ^ 2 - T₁) ^ 2 +
        (r₂ ^ 2 - T₂) ^ 2) :=
  rfl

/-- `Φ(B)`: the pole polynomial of the pole curve in force has a rational zero with input `B`. -/
def PoleSoluble [PoleCurve] (B : ℚ) : Prop :=
  ∃ (b : Fin 6 → ℚ) (e z r₁ r₂ w : ℚ), polePoly B b e z r₁ r₂ w = 0

/-- **PC** (pole completeness) for the pole curve in force. Every rational `B` with square
reduced denominator, `0 < B < 1/2` and `v_p(B) ≥ 4` for every `p ∈ S₀` satisfies `Φ(B)`.

At `PoleCurve.manuscript` this is Theorem 5.2 of the 11/5 manuscript. At `PoleCurve.congruent`
it is the Route K statement, a theorem from the hypothesis CR₃
(`ZInQ.poleCompleteness_of_certifiedRank`). -/
def PoleCompleteness [PoleCurve] : Prop :=
  ∀ B : ℚ, IsSquare B.den → 0 < B → B < 1 / 2 → (∀ p ∈ poleS0, 4 ≤ padicValRat p B) →
    PoleSoluble B

end ZInQ
