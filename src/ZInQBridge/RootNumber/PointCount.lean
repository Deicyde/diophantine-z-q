import ZInQBridge.AnalyticRank
import OAI.NumberTheory.RankCircuits.Analytic.HW.Model

/-!
# The Euler factors of `E_ℓ` at the primes not dividing `6ℓ`, by counting points

`E_m : y² = x(x − m)(x + 3m)` has the integral model `model m`, of discriminant `2304 m⁶`. At a prime
`q ∤ 6m` the reduction is an elliptic curve over `𝔽_q`, Mathlib's local polynomial of `E_m` is
`1 − a_q X + q X²` with `a_q = q + 1 − #E_m(𝔽_q)` (openai/math, `HW.VC.reduction_card`), and

  `#E_m(𝔽_q) = q + 1 + ∑_x χ_q(x(x − m)(x + 3m))`,

`χ_q` the quadratic character of `𝔽_q`. The substitution `x = −m u` turns the cubic of `E_m` into
`(−m)³` times the cubic `u(u + 1)(u − 3)` of `E_{−1}`, so

  `a_q(E_m) = χ_q(−m) · a_q(E_{−1})`.

That is `lp_curve`: the Euler factor of `E_ℓ` at `q ∤ 6ℓ` is the one of `E_{−1}` twisted by the Legendre
symbol `(−ℓ / q)`. No Galois representation enters.
-/

namespace ZInQ.Bridge.RootNumber

open Polynomial WeierstrassCurve OAI.NumberTheory.RankCircuits ZInQ.Manuscript

attribute [local instance] HW.pFact

/-- The integral model `y² = x³ + 2m x² − 3m² x` of `E_m : y² = x(x − m)(x + 3m)`. -/
def model (m : ℤ) : WeierstrassCurve ℤ := ⟨0, 2 * m, 0, -3 * m ^ 2, 0⟩

theorem model_map (m : ℤ) : (model m).map (Int.castRingHom ℚ) = curve (m : ℚ) := by
  ext <;> simp [model, curve]

theorem model_Δ (m : ℤ) : (model m).Δ = 2304 * m ^ 6 := by
  simp only [model, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- An integer not divisible by `p` is a unit of `ℤ_p`. -/
theorem isUnit_intCast_padicInt (p : ℕ) [Fact p.Prime] {n : ℤ} (h : ¬(p : ℤ) ∣ n) :
    IsUnit ((n : ℤ) : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  exact le_antisymm (PadicInt.norm_le_one _)
    (not_lt.mp fun hlt => h ((PadicInt.norm_int_lt_one_iff_dvd n).mp hlt))

/-- The local polynomial at a prime of good reduction of an integral model, with `2` and `3` units:
`1 − a_p X + p X²`, `a_p = p + 1 − #W(𝔽_p)`. The proof is adapted to a single prime from
`HW.eventually_lp` in openai/math, `lean/OAI/NumberTheory/RankCircuits/Analytic/HW/Model.lean`,
commit `25d68c071b4859f800ddbe07a3d51f37830104d2`, Apache License 2.0. -/
theorem lp_eq_of_isUnit {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ} (c : VariableChange ℚ)
    (e : c • E = W.map (Int.castRingHom ℚ)) (p : Nat.Primes)
    (h : IsUnit ((W.Δ : ℤ) : ℤ_[p.val])) (h₂ : IsUnit (2 : ℤ_[p.val])) (h₃ : IsUnit (3 : ℤ_[p.val])) :
    HW.lp E p = 1 - C (EC.curveTrace W p) * X + C (p.val : ℤ) * X ^ 2 := by
  let V := W.map (Int.castRingHom (PadicInt p.val))
  have : V.IsElliptic := by simpa [V, isElliptic_iff] using h
  obtain ⟨hg, he⟩ := HW.VC.reduction_card h₂ h₃ V (E.baseChange (Padic p.val))
    (c.map (algebraMap _ _)) (by
      rw [baseChange, map_variableChange, e, WeierstrassCurve.map_map]
      unfold V
      rw [WeierstrassCurve.map_map, Subsingleton.elim (RingHom.comp _ _) (RingHom.comp _ _)])
  rw [HW.lp, WeierstrassCurve.localPolynomial, ite_eq_left hg, he, HW.res_card,
    HW.VC.point_card_congr PadicInt.residueField]
  unfold V EC.curveTrace
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map,
    Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom _)]

section finiteField

variable (p : ℕ) [Fact p.Prime]

/-- The number of solutions of `y² = a` in `𝔽_p`, `p` odd, is `χ_p(a) + 1`. -/
theorem card_sqrts (hp : p ≠ 2) (a : ZMod p) :
    (Nat.card {y : ZMod p // y ^ 2 = a} : ℤ) = quadraticChar (ZMod p) a + 1 := by
  rw [← quadraticChar_card_sqrts ((ZMod.ringChar_zmod_n p).substr hp) a, Set.toFinset_card,
    Nat.card_eq_fintype_card]
  rfl

/-- `#E_m(𝔽_p) = p + 1 + ∑_x χ_p(x(x − m)(x + 3m))` for an odd prime `p ∤ 2304 m⁶`. -/
theorem card_point_model (m : ℤ) (hp : p ≠ 2) (hΔ : ¬(p : ℤ) ∣ 2304 * m ^ 6) :
    (Nat.card ((model m).map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) =
      p + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (x * (x - m) * (x + 3 * m)) := by
  set Wp := (model m).map (Int.castRingHom (ZMod p)) with hWp
  have hΔ' : Wp.Δ ≠ 0 := by
    rw [hWp, map_Δ, model_Δ]
    intro h0
    exact hΔ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa using h0))
  have hE : Wp.IsElliptic := by rw [isElliptic_iff]; exact hΔ'.isUnit
  have hns : ∀ x y : ZMod p, Wp.toAffine.Nonsingular x y ↔ y ^ 2 = x * (x - m) * (x + 3 * m) := by
    intro x y
    rw [← Affine.equation_iff_nonsingular, Affine.equation_iff]
    simp only [hWp, model, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, eq_intCast, Int.cast_zero,
      Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat, zero_mul, add_zero]
    constructor <;> intro h <;> linear_combination h
  have e1 : Wp.toAffine.Point ≃ Option (Σ x : ZMod p, {y : ZMod p // y ^ 2 = x * (x - m) * (x + 3 * m)}) :=
    (Affine.nonsingularPointEquiv Wp.toAffine).trans (Equiv.optionCongr
      ((Equiv.subtypeEquivRight fun xy : ZMod p × ZMod p => hns xy.1 xy.2).trans
        (Equiv.subtypeProdEquivSigmaSubtype fun x y : ZMod p => y ^ 2 = x * (x - m) * (x + 3 * m))))
  rw [Nat.card_congr e1, Finite.card_option, Nat.card_sigma]
  push_cast
  simp_rw [card_sqrts p hp]
  rw [Finset.sum_add_distrib]
  simp
  ring

/-- The character sum of `E_m` is `χ_p(−m)` times the one of `E_{−1}`. -/
theorem sum_quadraticChar_cubic (m : ℤ) (hm : ((m : ℤ) : ZMod p) ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x * (x - m) * (x + 3 * m)) =
      quadraticChar (ZMod p) ((-m : ℤ) : ZMod p) *
        ∑ u : ZMod p, quadraticChar (ZMod p) (u * (u + 1) * (u - 3)) := by
  have hm' : (((-m : ℤ)) : ZMod p) ≠ 0 := by simpa using hm
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ (((-m : ℤ)) : ZMod p) hm')]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h3 : quadraticChar (ZMod p) (((-m : ℤ)) : ZMod p) ^ 3 =
      quadraticChar (ZMod p) (((-m : ℤ)) : ZMod p) := by
    rw [pow_succ, quadraticChar_sq_one hm', one_mul]
  rw [Equiv.mulLeft₀_apply,
    show ((-m : ℤ) : ZMod p) * u * (((-m : ℤ) : ZMod p) * u - m) * (((-m : ℤ) : ZMod p) * u + 3 * m) =
      ((-m : ℤ) : ZMod p) ^ 3 * (u * (u + 1) * (u - 3)) by push_cast; ring,
    map_mul, map_pow, h3]

end finiteField

/-- The trace of Frobenius of `E_m` at a prime `q ∤ 6m` is `χ_q(−m)` times the one of `E_{−1}`. -/
theorem curveTrace_model (m : ℤ) (q : Nat.Primes) (h2 : q.val ≠ 2) (h3 : q.val ≠ 3)
    (hm : ¬(q.val : ℤ) ∣ m) :
    EC.curveTrace (model m) q = legendreSym q.val (-m) * EC.curveTrace (model (-1)) q := by
  have hq : Prime (q.val : ℤ) := Nat.prime_iff_prime_int.mp q.2
  have hpow : ∀ k : ℤ, ¬(q.val : ℤ) ∣ k → ¬(q.val : ℤ) ∣ 2304 * k ^ 6 := by
    intro k hk hd
    rcases hq.dvd_or_dvd hd with h | h
    · have h' : q.val ∣ 2304 := by exact_mod_cast h
      have h2304 : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
      rw [h2304] at h'
      rcases (Nat.Prime.dvd_mul q.2).mp h' with h'' | h''
      · exact h2 ((Nat.prime_dvd_prime_iff_eq q.2 Nat.prime_two).mp (q.2.dvd_of_dvd_pow h''))
      · exact h3 ((Nat.prime_dvd_prime_iff_eq q.2 Nat.prime_three).mp (q.2.dvd_of_dvd_pow h''))
    · exact hk (hq.dvd_of_dvd_pow h)
  have hm0 : ((m : ℤ) : ZMod q.val) ≠ 0 := fun h0 =>
    hm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  have h1 : ¬(q.val : ℤ) ∣ (-1 : ℤ) := by
    rw [Int.dvd_neg]
    exact fun h => q.2.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  have hm1 : (((-1 : ℤ) : ℤ) : ZMod q.val) ≠ 0 := fun h0 =>
    h1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  have ca := card_point_model q.val m h2 (hpow m hm)
  have cb := card_point_model q.val (-1) h2 (hpow (-1) h1)
  have sa := sum_quadraticChar_cubic q.val m hm0
  have sb := sum_quadraticChar_cubic q.val (-1) hm1
  have e1 : ((-(-1 : ℤ) : ℤ) : ZMod q.val) = 1 := by norm_num
  rw [e1, map_one, one_mul] at sb
  simp only [EC.curveTrace, ca, cb, sa, sb, legendreSym]
  ring

/-- **The Euler factor of `E_{−1} : y² = x(x + 1)(x − 3)` at a prime `q ≥ 5`** is
`1 − a_q X + q X²`. -/
theorem lp_curve_neg_one (q : Nat.Primes) (h2 : q.val ≠ 2) (h3 : q.val ≠ 3) :
    HW.lp (curve (-1)) q =
      1 - C (EC.curveTrace (model (-1)) q) * X + C (q.val : ℤ) * X ^ 2 := by
  have hq : Prime (q.val : ℤ) := Nat.prime_iff_prime_int.mp q.2
  have e : (1 : VariableChange ℚ) • curve (-1) = (model (-1)).map (Int.castRingHom ℚ) := by
    rw [one_smul, model_map]; norm_num
  have hn : ∀ n : ℕ, n.Prime → q.val ≠ n → ¬(q.val : ℤ) ∣ (n : ℤ) := by
    intro n hn hne hd
    exact hne ((Nat.prime_dvd_prime_iff_eq q.2 hn).mp (by exact_mod_cast hd))
  refine lp_eq_of_isUnit 1 e q ?_ ?_ ?_
  · apply isUnit_intCast_padicInt
    rw [model_Δ]
    intro hd
    rcases hq.dvd_or_dvd hd with h | h
    · have h' : q.val ∣ 2304 := by exact_mod_cast h
      have h2304 : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
      rw [h2304] at h'
      rcases (Nat.Prime.dvd_mul q.2).mp h' with h'' | h''
      · exact h2 ((Nat.prime_dvd_prime_iff_eq q.2 Nat.prime_two).mp (q.2.dvd_of_dvd_pow h''))
      · exact h3 ((Nat.prime_dvd_prime_iff_eq q.2 Nat.prime_three).mp (q.2.dvd_of_dvd_pow h''))
    · have := hq.dvd_of_dvd_pow h
      rw [Int.dvd_neg] at this
      exact q.2.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  · simpa using isUnit_intCast_padicInt q.val (hn 2 Nat.prime_two h2)
  · simpa using isUnit_intCast_padicInt q.val (hn 3 Nat.prime_three h3)

/-- **The Euler factor of `E_ℓ` at a prime `q ∤ 6ℓ` is the one of `E_{−1}` twisted by the Legendre symbol
`(−ℓ / q)`**: it is `1 − (−ℓ / q) a_q X + q X²`, with `a_q` the trace of Frobenius of `E_{−1}`. -/
theorem lp_curve (ℓ : ℕ) (q : Nat.Primes) (h2 : q.val ≠ 2) (h3 : q.val ≠ 3) (hℓ : ¬q.val ∣ ℓ) :
    HW.lp (curve (ℓ : ℚ)) q =
      1 - C (legendreSym q.val (-(ℓ : ℤ)) * EC.curveTrace (model (-1)) q) * X +
        C (q.val : ℤ) * X ^ 2 := by
  have hq : Prime (q.val : ℤ) := Nat.prime_iff_prime_int.mp q.2
  have hℓ' : ¬(q.val : ℤ) ∣ (ℓ : ℤ) := by exact_mod_cast hℓ
  have e : (1 : VariableChange ℚ) • curve (ℓ : ℚ) = (model (ℓ : ℤ)).map (Int.castRingHom ℚ) := by
    rw [one_smul, model_map]; norm_num
  have hn : ∀ n : ℕ, n.Prime → q.val ≠ n → ¬(q.val : ℤ) ∣ (n : ℤ) := by
    intro n hn hne hd
    exact hne ((Nat.prime_dvd_prime_iff_eq q.2 hn).mp (by exact_mod_cast hd))
  rw [← curveTrace_model (ℓ : ℤ) q h2 h3 hℓ']
  refine lp_eq_of_isUnit 1 e q ?_ ?_ ?_
  · apply isUnit_intCast_padicInt
    rw [model_Δ]
    intro hd
    rcases hq.dvd_or_dvd hd with h | h
    · have h' : q.val ∣ 2304 := by exact_mod_cast h
      have h2304 : (2304 : ℕ) = 2 ^ 8 * 3 ^ 2 := by norm_num
      rw [h2304] at h'
      rcases (Nat.Prime.dvd_mul q.2).mp h' with h'' | h''
      · exact h2 ((Nat.prime_dvd_prime_iff_eq q.2 Nat.prime_two).mp (q.2.dvd_of_dvd_pow h''))
      · exact h3 ((Nat.prime_dvd_prime_iff_eq q.2 Nat.prime_three).mp (q.2.dvd_of_dvd_pow h''))
    · exact hℓ' (hq.dvd_of_dvd_pow h)
  · simpa using isUnit_intCast_padicInt q.val (hn 2 Nat.prime_two h2)
  · simpa using isUnit_intCast_padicInt q.val (hn 3 Nat.prime_three h3)

end ZInQ.Bridge.RootNumber
