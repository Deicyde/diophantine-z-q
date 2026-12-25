import ZInQKernel.Model.Field.ShortWeierstrass

/-!
# Proposition 0: the 2-coverings of `C_d` and the 2-Selmer group

`docs/research/nt-prop0.md` §1. For a field `K` and `d, a, b ∈ K`, the 2-covering of
`C_d : y² = x³ − d²x` attached to `(a, b)` is

```
D_{a,b} :  a z₁² − b z₂² = d w²,   a z₁² − ab z₃² = −d w²    in ℙ³.
```

* `Loc K d a b` is its solubility in "x-form": `a, b` are squares, or some `x ∈ K` makes `x/a`,
  `(x − d)/b` and `(x + d)/(ab)` squares (zero allowed). `cov_iff_loc` shows that this is
  `D_{a,b}(K) ≠ ∅`, and `loc_iff_kummer` (Lemma 1.2) that it says `(a, b)` lies in the image of
  the Kummer map `δ_K : C_d(K) → (K*/K*²)²` (`kummer`).
* `loc_congr_sq` (Inv) and `loc_torsion` (Tor) are the two remarks of §2 used at every place.
* `Sel2 d` is the set of pairs of squarefree integers whose covering is soluble over `ℝ` and every
  `ℚ_p`: the 2-Selmer group of `C_d` (§1.3).
-/

namespace ZInQ.RouteK.Selmer

open WeierstrassCurve WeierstrassCurve.Affine

section Field

variable {K : Type*} [Field K]

/-- `u ≡ v` in `K*/K*²`, written as `u = v s²` with `s ≠ 0`. -/
def SqEq (u v : K) : Prop := ∃ s : K, s ≠ 0 ∧ u = v * s ^ 2

theorem SqEq.refl (u : K) : SqEq u u := ⟨1, one_ne_zero, by ring⟩

theorem SqEq.symm {u v : K} (h : SqEq u v) : SqEq v u := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by field_simp⟩

theorem SqEq.trans {u v w : K} (h₁ : SqEq u v) (h₂ : SqEq v w) : SqEq u w := by
  obtain ⟨s, hs, rfl⟩ := h₁
  obtain ⟨t, ht, rfl⟩ := h₂
  exact ⟨t * s, mul_ne_zero ht hs, by ring⟩

theorem SqEq.mul {u v u' v' : K} (h : SqEq u v) (h' : SqEq u' v') : SqEq (u * u') (v * v') := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨s * t, mul_ne_zero hs ht, by ring⟩

/-- `u ≡ v` makes `u v` a square. -/
theorem SqEq.isSquare_mul {u v : K} (h : SqEq u v) : IsSquare (u * v) := by
  obtain ⟨s, -, rfl⟩ := h
  exact ⟨v * s, by ring⟩

theorem SqEq.ne_zero {u v : K} (h : SqEq u v) (hv : v ≠ 0) : u ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  exact mul_ne_zero hv (pow_ne_zero 2 hs)

/-- For `v ≠ 0`, `u ≡ v` iff `u ≠ 0` and `u v` is a square. -/
theorem sqEq_iff_isSquare_mul {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    SqEq u v ↔ IsSquare (u * v) := by
  refine ⟨SqEq.isSquare_mul, fun ⟨r, hr⟩ => ⟨r / v, ?_, ?_⟩⟩
  · rintro h
    rw [div_eq_zero_iff, or_iff_left hv] at h
    subst h
    exact mul_ne_zero hu hv (by rw [hr, mul_zero])
  · rw [div_pow, sq r, ← hr]
    field_simp

theorem isSquare_mul_sq_iff {u c : K} (hc : c ≠ 0) : IsSquare (u * c ^ 2) ↔ IsSquare u := by
  refine ⟨fun h => ?_, fun h => h.mul (IsSquare.sq c)⟩
  have := h.mul (IsSquare.sq c⁻¹)
  rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, mul_one] at this

theorem isSquare_div_sq_iff {u c : K} (hc : c ≠ 0) : IsSquare (u / c ^ 2) ↔ IsSquare u := by
  rw [div_eq_mul_inv, ← inv_pow, isSquare_mul_sq_iff (inv_ne_zero hc)]

/-- `u ≡ v` transports squareness. -/
theorem SqEq.isSquare_iff {u v : K} (h : SqEq u v) : IsSquare u ↔ IsSquare v := by
  obtain ⟨s, hs, rfl⟩ := h
  exact isSquare_mul_sq_iff hs

/-- The 2-covering `D_{a,b}` of `C_d` in "x-form" (nt-prop0 §1.1): `a` and `b` are squares, or
there is `x ∈ K` with `x/a`, `(x − d)/b` and `(x + d)/(ab)` squares (zero allowed). For `a, b ≠ 0`
this is `D_{a,b}(K) ≠ ∅` (`cov_iff_loc`). -/
def Loc (K : Type*) [Field K] (d a b : K) : Prop :=
  (IsSquare a ∧ IsSquare b) ∨
    ∃ x : K, IsSquare (x / a) ∧ IsSquare ((x - d) / b) ∧ IsSquare ((x + d) / (a * b))

/-- **(Inv)** `Loc` depends only on the square classes of `a` and `b`, with the same `x`. -/
theorem loc_mul_sq_iff {d a b s t : K} (hs : s ≠ 0) (ht : t ≠ 0) :
    Loc K d (a * s ^ 2) (b * t ^ 2) ↔ Loc K d a b := by
  have h1 : ∀ x : K, x / (a * s ^ 2) = x / a / s ^ 2 := fun x => by rw [div_div]
  have h2 : ∀ x : K, x / (b * t ^ 2) = x / b / t ^ 2 := fun x => by rw [div_div]
  have h3 : ∀ x : K, x / (a * s ^ 2 * (b * t ^ 2)) = x / (a * b) / (s * t) ^ 2 := fun x => by
    rw [div_div]; ring_nf
  simp only [Loc, isSquare_mul_sq_iff hs, isSquare_mul_sq_iff ht, h1, h2, h3,
    isSquare_div_sq_iff hs, isSquare_div_sq_iff ht, isSquare_div_sq_iff (mul_ne_zero hs ht)]

/-- **(Inv)**, in the form `a ≡ a'`, `b ≡ b'`. -/
theorem loc_congr_sq {d a b a' b' : K} (ha : SqEq a a') (hb : SqEq b b') :
    Loc K d a b ↔ Loc K d a' b' := by
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  exact loc_mul_sq_iff hs ht

/-- **(Tor)** A witness `x` of the second alternative of `Loc` is either one of `0, d, −d`, and then
`(a, b)` is the torsion class `(−1, −d)`, `(d, 2)` or `(−d, −2d)`, or `x, x ∓ d` are nonzero with
`x ≡ a`, `x − d ≡ b`, `x + d ≡ ab`, and `x(x − d)(x + d)` is a square. -/
theorem loc_torsion {d a b x : K} (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : IsSquare (x / a)) (h₂ : IsSquare ((x - d) / b)) (h₃ : IsSquare ((x + d) / (a * b))) :
    (x = 0 ∧ SqEq a (-1) ∧ SqEq b (-d)) ∨ (x = d ∧ SqEq a d ∧ SqEq b 2) ∨
      (x = -d ∧ SqEq a (-d) ∧ SqEq b (-2 * d)) ∨
      (x ≠ 0 ∧ x - d ≠ 0 ∧ x + d ≠ 0 ∧ SqEq x a ∧ SqEq (x - d) b ∧ SqEq (x + d) (a * b) ∧
        IsSquare (x * (x - d) * (x + d))) := by
  obtain ⟨r₁, e₁⟩ := h₁
  obtain ⟨r₂, e₂⟩ := h₂
  obtain ⟨r₃, e₃⟩ := h₃
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have f₁ : x = a * r₁ ^ 2 := by rw [sq, ← e₁]; field_simp
  have f₂ : x - d = b * r₂ ^ 2 := by rw [sq, ← e₂]; field_simp
  have f₃ : x + d = a * b * r₃ ^ 2 := by rw [sq, ← e₃]; field_simp
  have nz : ∀ {u c r : K}, u ≠ 0 → u = c * r ^ 2 → r ≠ 0 := fun hu h hr => by
    rw [hr] at h; exact hu (by rw [h]; ring)
  by_cases hx0 : x = 0
  · subst hx0
    have hr₂ : r₂ ≠ 0 := nz (neg_ne_zero.mpr hd) (by rw [← f₂]; ring)
    have hr₃ : r₃ ≠ 0 := nz hd (by rw [← f₃]; ring)
    have g : a * r₃ ^ 2 + r₂ ^ 2 = 0 := by
      have : b * (a * r₃ ^ 2 + r₂ ^ 2) = 0 := by linear_combination -f₂ - f₃
      exact (mul_eq_zero.mp this).resolve_left hb
    refine Or.inl ⟨rfl, ⟨r₂ / r₃, div_ne_zero hr₂ hr₃, ?_⟩, ⟨r₂⁻¹, inv_ne_zero hr₂, ?_⟩⟩
    · field_simp
      linear_combination g
    · field_simp
      linear_combination -f₂
  by_cases hxd : x - d = 0
  · have hx : x = d := sub_eq_zero.mp hxd
    subst hx
    have hr₁ : r₁ ≠ 0 := nz hd f₁
    have hr₃ : r₃ ≠ 0 := nz (mul_ne_zero h2 hd) (by rw [two_mul, f₃])
    have g : b * r₃ ^ 2 - 2 * r₁ ^ 2 = 0 := by
      have : a * (b * r₃ ^ 2 - 2 * r₁ ^ 2) = 0 := by linear_combination 2 * f₁ - f₃
      exact (mul_eq_zero.mp this).resolve_left ha
    refine Or.inr (Or.inl ⟨rfl, ⟨r₁⁻¹, inv_ne_zero hr₁, ?_⟩, ⟨r₁ / r₃, div_ne_zero hr₁ hr₃, ?_⟩⟩)
    · field_simp
      linear_combination -f₁
    · field_simp
      linear_combination g
  by_cases hxd' : x + d = 0
  · have hx : x = -d := eq_neg_of_add_eq_zero_left hxd'
    subst hx
    have hr₁ : r₁ ≠ 0 := nz (neg_ne_zero.mpr hd) f₁
    have hr₂ : r₂ ≠ 0 := nz (by intro h; apply mul_ne_zero h2 hd; linear_combination -h) f₂
    refine Or.inr (Or.inr (Or.inl ⟨rfl, ⟨r₁⁻¹, inv_ne_zero hr₁, ?_⟩,
      ⟨r₂⁻¹, inv_ne_zero hr₂, ?_⟩⟩))
    · field_simp
      linear_combination -f₁
    · field_simp
      linear_combination -f₂
  have hr₁ : r₁ ≠ 0 := nz hx0 f₁
  have hr₂ : r₂ ≠ 0 := nz hxd f₂
  have hr₃ : r₃ ≠ 0 := nz hxd' f₃
  refine Or.inr (Or.inr (Or.inr ⟨hx0, hxd, hxd', ⟨r₁, hr₁, f₁⟩, ⟨r₂, hr₂, f₂⟩, ⟨r₃, hr₃, f₃⟩,
    ⟨a * b * r₁ * r₂ * r₃, ?_⟩⟩))
  rw [show x * (x - d) * (x + d) = (a * r₁ ^ 2) * (b * r₂ ^ 2) * (a * b * r₃ ^ 2) by
    rw [← f₁, ← f₂, ← f₃]]
  ring

/-- Cancellation in `K*/K*²`: from `ab ≡ c` and `b ≡ e` (with `e ≠ 0`) get `a ≡ ce`. -/
theorem sqEq_of_mul_sqEq {a b c e : K} (h₁ : SqEq (a * b) c) (h₂ : SqEq b e) (he : e ≠ 0) :
    SqEq a (c * e) := by
  obtain ⟨s, hs, e₁⟩ := h₁
  obtain ⟨t, ht, rfl⟩ := h₂
  refine ⟨s / (e * t), div_ne_zero hs (mul_ne_zero he ht), ?_⟩
  field_simp
  linear_combination e₁

/-- A square factor can be dropped: `u ≡ v e²`, `e ≠ 0`, gives `u ≡ v`. -/
theorem SqEq.of_mul_sq {u v e : K} (h : SqEq u (v * e ^ 2)) (he : e ≠ 0) : SqEq u v :=
  h.trans ⟨e, he, rfl⟩

/-- **(Inv)** with the torsion witnesses (proof of Lemma 1.2, ⇒): the covering of a torsion class
`(d^i (−1)^j, 2^i (−d)^j)`, `i, j ∈ {0, 1}`, is soluble, hence so is that of any `(a, b)` in such
a class. -/
theorem loc_of_sqEq_torsion {d a b : K} (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) {i j : ℕ} (hi : i < 2)
    (hj : j < 2) (ha : SqEq a (d ^ i * (-1) ^ j)) (hb : SqEq b (2 ^ i * (-d) ^ j)) :
    Loc K d a b := by
  rw [loc_congr_sq ha hb]
  interval_cases i <;> interval_cases j
  · exact Or.inl ⟨⟨1, by ring⟩, ⟨1, by ring⟩⟩
  · refine Or.inr ⟨0, ⟨0, by simp⟩, ⟨1, ?_⟩, ⟨1, ?_⟩⟩ <;> field_simp <;> ring
  · refine Or.inr ⟨d, ⟨1, ?_⟩, ⟨0, by simp⟩, ⟨1, ?_⟩⟩ <;>
      first | (field_simp; done) | (field_simp; ring)
  · refine Or.inr ⟨-d, ⟨1, ?_⟩, ⟨1, ?_⟩, ⟨0, by simp⟩⟩ <;>
      first | (field_simp; done) | (field_simp; ring)

/-! ### The projective covering -/

/-- The 2-covering `D_{a,b} : a z₁² − b z₂² = d w², a z₁² − ab z₃² = −d w²` has a `K`-point. -/
def Cov (K : Type*) [Field K] (d a b : K) : Prop :=
  ∃ z₁ z₂ z₃ w : K, ¬(z₁ = 0 ∧ z₂ = 0 ∧ z₃ = 0 ∧ w = 0) ∧
    a * z₁ ^ 2 - b * z₂ ^ 2 = d * w ^ 2 ∧ a * z₁ ^ 2 - a * b * z₃ ^ 2 = -d * w ^ 2

/-- The x-form of the covering (nt-prop0 §1.1). -/
theorem cov_iff_loc {d a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : Cov K d a b ↔ Loc K d a b := by
  constructor
  · rintro ⟨z₁, z₂, z₃, w, hne, e₁, e₂⟩
    by_cases hw : w = 0
    · subst hw
      have g₁ : a * z₁ ^ 2 = b * z₂ ^ 2 := by linear_combination e₁
      have g₂ : z₁ ^ 2 = b * z₃ ^ 2 := by
        have : a * (z₁ ^ 2 - b * z₃ ^ 2) = 0 := by linear_combination e₂
        linear_combination (mul_eq_zero.mp this).resolve_left ha
      have hz₁ : z₁ ≠ 0 := by
        rintro rfl
        have : z₂ = 0 := by
          have := g₁; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero] at this
          exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp
            ((mul_eq_zero.mp this.symm).resolve_left hb)
        have h3 : z₃ = 0 := by
          have := g₂; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
          exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp
            ((mul_eq_zero.mp this.symm).resolve_left hb)
        exact hne ⟨rfl, this, h3, rfl⟩
      have hz₃ : z₃ ≠ 0 := by
        rintro rfl; apply hz₁; simpa using g₂
      refine Or.inl ⟨⟨z₂ / z₃, ?_⟩, ⟨z₁ / z₃, ?_⟩⟩
      · field_simp
        have : z₁ ^ 2 * (a * z₃ ^ 2 - z₂ ^ 2) = 0 := by
          linear_combination z₃ ^ 2 * g₁ - z₂ ^ 2 * g₂
        linear_combination (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hz₁)
      · field_simp
        linear_combination -g₂
    · refine Or.inr ⟨a * (z₁ / w) ^ 2, ⟨z₁ / w, ?_⟩, ⟨z₂ / w, ?_⟩, ⟨z₃ / w, ?_⟩⟩
      · field_simp
      · field_simp
        linear_combination e₁
      · field_simp
        linear_combination e₂
  · rintro (⟨⟨s, hs⟩, ⟨t, ht⟩⟩ | ⟨x, ⟨r₁, e₁⟩, ⟨r₂, e₂⟩, ⟨r₃, e₃⟩⟩)
    · have hs0 : s ≠ 0 := by rintro rfl; exact ha (by rw [hs, mul_zero])
      have ht0 : t ≠ 0 := by rintro rfl; exact hb (by rw [ht, mul_zero])
      refine ⟨1 / s, 1 / t, 1 / (s * t), 0, fun h => one_div_ne_zero hs0 h.1, ?_, ?_⟩
      · rw [hs, ht]; field_simp; ring
      · rw [hs, ht]; field_simp; ring
    · refine ⟨r₁, r₂, r₃, 1, fun h => one_ne_zero h.2.2.2, ?_, ?_⟩
      · have f₁ : a * r₁ ^ 2 = x := by rw [sq, ← e₁]; field_simp
        have f₂ : b * r₂ ^ 2 = x - d := by rw [sq, ← e₂]; field_simp
        rw [f₁, f₂]; ring
      · have f₁ : a * r₁ ^ 2 = x := by rw [sq, ← e₁]; field_simp
        have f₃ : a * b * r₃ ^ 2 = x + d := by rw [sq, ← e₃]; field_simp
        rw [f₁, f₃]; ring

/-! ### The Kummer map (Lemma 1.2) -/

/-- The Kummer map `δ_K : C_d(K) → K* × K*` of the complete 2-descent on `C_d : y² = x³ − d²x`
(`shortCurve (−d²)`), with values read in `(K*/K*²)²`: `δ(O) = (1, 1)`, `δ(0, 0) = (−1, −d)`,
`δ(d, 0) = (d, 2)`, `δ(−d, 0) = (−d, −2d)` and `δ(x, y) = (x, x − d)` otherwise
(Silverman X.1.4). -/
noncomputable def kummer [DecidableEq K] (d : K) : (shortCurve (-d ^ 2)).toAffine.Point → K × K
  | .zero => (1, 1)
  | .some x _ _ =>
    if x = 0 then (-1, -d) else if x = d then (d, 2) else if x = -d then (-d, -2 * d)
    else (x, x - d)

/-- **Lemma 1.2** (nt-prop0 §1.2). For `a, b ≠ 0`, the covering `D_{a,b}` is soluble over `K` iff
`(a, b)` lies in the image of the Kummer map in `(K*/K*²)²`. -/
theorem loc_iff_kummer [DecidableEq K] {d a b : K} (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) :
    Loc K d a b ↔ ∃ P, SqEq a (kummer d P).1 ∧ SqEq b (kummer d P).2 := by
  have hΔ : (shortCurve (-d ^ 2)).Δ ≠ 0 := by
    rw [shortCurve_Δ]
    have : (-64 : K) * (-d ^ 2) ^ 3 = 2 ^ 6 * d ^ 6 := by ring
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hd)
  have hd2 : d ≠ -d := fun h => mul_ne_zero h2 hd (by linear_combination h)
  constructor
  · rintro (⟨⟨s, hs⟩, ⟨t, ht⟩⟩ | ⟨x, h₁, h₂, h₃⟩)
    · have hs0 : s ≠ 0 := by rintro rfl; exact ha (by rw [hs, mul_zero])
      have ht0 : t ≠ 0 := by rintro rfl; exact hb (by rw [ht, mul_zero])
      exact ⟨.zero, ⟨s, hs0, by rw [hs]; simp [kummer]; ring⟩,
        ⟨t, ht0, by rw [ht]; simp [kummer]; ring⟩⟩
    · have hx3 := loc_torsion h2 hd ha hb h₁ h₂ h₃
      obtain ⟨r₁, e₁⟩ := h₁
      obtain ⟨r₂, e₂⟩ := h₂
      obtain ⟨r₃, e₃⟩ := h₃
      have f₁ : x = a * r₁ ^ 2 := by rw [sq, ← e₁]; field_simp
      have f₂ : x - d = b * r₂ ^ 2 := by rw [sq, ← e₂]; field_simp
      have f₃ : x + d = a * b * r₃ ^ 2 := by rw [sq, ← e₃]; field_simp
      have hP : (shortCurve (-d ^ 2)).toAffine.Nonsingular x (a * b * r₁ * r₂ * r₃) := by
        refine (equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ?_
        rw [shortCurve_equation_iff]
        have : x ^ 3 + -d ^ 2 * x = x * (x - d) * (x + d) := by ring
        rw [this, show x * (x - d) * (x + d) = (a * r₁ ^ 2) * (b * r₂ ^ 2) * (a * b * r₃ ^ 2) by
          rw [← f₁, ← f₂, ← f₃]]
        ring
      refine ⟨.some x _ hP, ?_⟩
      rcases hx3 with ⟨rfl, ha', hb'⟩ | ⟨rfl, ha', hb'⟩ | ⟨rfl, ha', hb'⟩ |
        ⟨hx0, hxd, hxd', ha', hb', -, -⟩
      · simpa [kummer] using ⟨ha', hb'⟩
      · simpa [kummer, hd] using ⟨ha', hb'⟩
      · rw [neg_mul] at hb'
        simpa [kummer, hd, hd2.symm] using ⟨ha', hb'⟩
      · have hx1 : x ≠ d := fun h => hxd (sub_eq_zero.mpr h)
        have hx2 : x ≠ -d := fun h => hxd' (by rw [h]; ring)
        simpa [kummer, hx0, hx1, hx2] using ⟨ha'.symm, hb'.symm⟩
  · rintro ⟨P, ha', hb'⟩
    rw [loc_congr_sq ha' hb']
    rcases P with _ | ⟨x, y, hP⟩
    · exact Or.inl ⟨⟨1, by simp [kummer]⟩, ⟨1, by simp [kummer]⟩⟩
    have heq : y ^ 2 = x * (x - d) * (x + d) := by
      have := (shortCurve_equation_iff _ x y).mp hP.1; rw [this]; ring
    simp only [kummer]
    split_ifs with hx0 hx1 hx2
    · refine Or.inr ⟨0, ⟨0, by simp⟩, ⟨1, ?_⟩, ⟨1, ?_⟩⟩
      · field_simp; ring
      · field_simp; ring
    · refine Or.inr ⟨d, ⟨1, ?_⟩, ⟨0, by simp⟩, ⟨1, ?_⟩⟩
      · field_simp
      · field_simp; ring
    · refine Or.inr ⟨-d, ⟨1, ?_⟩, ⟨1, ?_⟩, ⟨0, by simp⟩⟩
      · field_simp
      · field_simp; ring
    · have h1 : x - d ≠ 0 := sub_ne_zero.mpr hx1
      have h2' : x + d ≠ 0 := fun h => hx2 (eq_neg_of_add_eq_zero_left h)
      refine Or.inr ⟨x, ⟨1, ?_⟩, ⟨1, ?_⟩, ⟨y / (x * (x - d)), ?_⟩⟩
      · field_simp
      · field_simp
      · field_simp
        rw [heq]; ring

end Field

/-! ### The 2-Selmer group and the hypothesis in the literature's form -/

/-- The 2-Selmer group of `C_d : y² = x³ − d²x` (nt-prop0 §1.3): the pairs `(a, b)` of squarefree
integers (signs allowed) whose 2-covering `D_{a,b}` is soluble over `ℝ` and over every `ℚ_p`. By
Lemma 1.2 (`loc_iff_kummer`) over each completion and Silverman X.1.4 (the connecting map of
`0 → C_d[2] → C_d → C_d → 0` is the Kummer map `kummer` under `H¹(ℚ_v, C_d[2]) ≅ (ℚ_v*/ℚ_v*²)²`),
this is the textbook `Sel₂(C_d/ℚ) ⊆ H¹(ℚ, C_d[2]) ≅ (ℚ*/ℚ*²)²`, each square class of `ℚ*` written
by its squarefree integer representative. -/
def Sel2 (d : ℕ) : Set (ℤ × ℤ) :=
  {ab | Squarefree ab.1 ∧ Squarefree ab.2 ∧ Loc ℝ d ab.1 ab.2 ∧
    ∀ (p : ℕ) [Fact p.Prime], Loc ℚ_[p] d ab.1 ab.2}

/-- A squarefree integer that is a square in `ℚ` is `1`. -/
theorem eq_one_of_squarefree_of_isSquare {z : ℤ} (hz : Squarefree z) (h : IsSquare (z : ℚ)) :
    z = 1 := by
  obtain ⟨r, rfl⟩ := Rat.isSquare_intCast_iff.mp h
  rcases Int.isUnit_iff.mp (hz r dvd_rfl) with rfl | rfl <;> rfl

end ZInQ.RouteK.Selmer
