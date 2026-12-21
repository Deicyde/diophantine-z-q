import ZInQBridge.RootNumber.PointCount
import ZInQBridge.RootNumber.QuadChar
import OAI.NumberTheory.RankCircuits.XL.Classic.Song
import OAI.NumberTheory.RankCircuits.XL.Classic.Stages

/-!
# Euler data twisted by the Jacobi character

openai/math describes the Euler data of an elliptic curve by an `Atlas`: at each prime `q` a trace `a_q`, and
whether `q` is good; the Euler factor is `1 − a_q X + q X²` at good `q` and `1 − a_q X` otherwise
(`Atlas.poly`), and the coefficients `a_n` of the `L`-series come from these by the usual recursion
(`Atlas.coeff`). This file

* twists an atlas by the Jacobi character `n ↦ J(n | ℓ)`: `twistAtlas A ℓ` has trace `J(q | ℓ) a_q` and is
  good where `A` is good and `q ∤ ℓ`; its coefficients are `J(n | ℓ) a_n` (`twistAtlas_coeff`);
* shows that the Euler factors of any atlas do not vanish on `Re s ≥ 1` (`atlas_poly_eval_ne`);
* reads off, from an atlas `A` that matches the Euler factors of `E_{−1} : y² = x(x + 1)(x − 3)`, that every
  prime `q ≥ 5` is good for `A` with the trace of `E_{−1}` (`atlas_neg_one`), so that a level of `A` is
  `2^a 3^b` (`level_eq`), and that the twist of `A` by `J(· | ℓ)` has the Euler factors of `E_ℓ` at every
  prime `q ∤ 6ℓ` (`lp_curve_eq_twist`).
-/

namespace ZInQ.Bridge.RootNumber

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL.Classic Polynomial ZInQ.Manuscript
open scoped NumberTheorySymbols

attribute [local instance] HW.pFact

/-- `J(q | ℓ) = 0` for a prime `q ∣ ℓ`. -/
theorem jacobiSym_prime_of_dvd {ℓ : ℕ} (hℓ : 0 < ℓ) (q : Nat.Primes) (hd : q.val ∣ ℓ) :
    J((q.val : ℤ) | ℓ) = 0 := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
  intro hc
  exact q.2.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc hd)

/-- `J(q | ℓ)² = 1` for a prime `q ∤ ℓ`. -/
theorem jacobiSym_prime_sq {ℓ : ℕ} (q : Nat.Primes) (hd : ¬q.val ∣ ℓ) :
    J((q.val : ℤ) | ℓ) ^ 2 = 1 := by
  apply jacobiSym.sq_one
  rw [Int.gcd_natCast_natCast]
  exact (Nat.Prime.coprime_iff_not_dvd q.2).mpr hd

/-- **The twist of Euler data by the Jacobi character `J(· | ℓ)`.** -/
def twistAtlas (A : Atlas) (ℓ : ℕ) (hℓ : 0 < ℓ) : Atlas where
  good q := A.good q ∧ ¬q.val ∣ ℓ
  trace q := J((q.val : ℤ) | ℓ) * A.trace q
  often := by
    filter_upwards [A.often, HW.eventually_large ℓ] with q hq hl
    exact ⟨hq, fun hd => absurd (Nat.le_of_dvd hℓ hd) (not_le.mpr hl)⟩
  hasse q := by
    have h := A.hasse q
    have hq : (0 : ℤ) ≤ ((q : ℕ) : ℤ) := by positivity
    rcases jacobiSym.trichotomy ((q : ℕ) : ℤ) ℓ with h0 | h0 | h0 <;> rw [h0] <;> nlinarith
  bad q hq := by
    by_cases hd : q.val ∣ ℓ
    · rw [jacobiSym_prime_of_dvd hℓ q hd, zero_mul, abs_zero]
      exact zero_le_one
    · have h1 := A.bad q (fun hg => hq ⟨hg, hd⟩)
      rw [abs_mul]
      rcases jacobiSym.trichotomy ((q : ℕ) : ℤ) ℓ with h0 | h0 | h0 <;> rw [h0] <;> simp [h1]

variable (A : Atlas) {ℓ : ℕ} (hℓ : 0 < ℓ)

theorem twistAtlas_trace (q : Nat.Primes) :
    (twistAtlas A ℓ hℓ).trace q = J((q.val : ℤ) | ℓ) * A.trace q := rfl

theorem twistAtlas_det (q : Nat.Primes) (hq : ¬q.val ∣ ℓ) :
    (twistAtlas A ℓ hℓ).det q = A.det q := by
  by_cases hg : A.good q
  · have h1 : (twistAtlas A ℓ hℓ).good q := ⟨hg, hq⟩
    simp only [Atlas.det, ite_eq_left h1, ite_eq_left hg]
  · have h1 : ¬(twistAtlas A ℓ hℓ).good q := fun h => hg h.1
    simp only [Atlas.det, ite_eq_right h1, ite_eq_right hg]

theorem twistAtlas_det_of_dvd (q : Nat.Primes) (hq : q.val ∣ ℓ) :
    (twistAtlas A ℓ hℓ).det q = 0 := by
  have h1 : ¬(twistAtlas A ℓ hℓ).good q := fun h => h.2 hq
  simp only [Atlas.det, ite_eq_right h1]

theorem twistAtlas_pp (q : Nat.Primes) :
    ∀ k : ℕ, (twistAtlas A ℓ hℓ).pp q k = J((q.val : ℤ) | ℓ) ^ k * A.pp q k
  | 0 => by simp [Atlas.pp]
  | 1 => by simp [Atlas.pp, twistAtlas]
  | k + 2 => by
    have e1 : (twistAtlas A ℓ hℓ).pp q (k + 2) =
        (twistAtlas A ℓ hℓ).trace q * (twistAtlas A ℓ hℓ).pp q (k + 1) -
          (twistAtlas A ℓ hℓ).det q * (twistAtlas A ℓ hℓ).pp q k := rfl
    have e2 : A.pp q (k + 2) = A.trace q * A.pp q (k + 1) - A.det q * A.pp q k := rfl
    rw [e1, e2, twistAtlas_pp q (k + 1), twistAtlas_pp q k, twistAtlas_trace]
    by_cases hd : q.val ∣ ℓ
    · rw [twistAtlas_det_of_dvd A hℓ q hd, jacobiSym_prime_of_dvd hℓ q hd]
      ring
    · rw [twistAtlas_det A hℓ q hd]
      linear_combination (A.det q * A.pp q k * J((q.val : ℤ) | ℓ) ^ k) * jacobiSym_prime_sq q hd

/-- **The coefficients of the twisted `L`-series** are `J(n | ℓ) a_n`. -/
theorem twistAtlas_coeff (n : ℕ) :
    (twistAtlas A ℓ hℓ).coeff n = J((n : ℤ) | ℓ) * A.coeff n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp _ =>
    let q : Nat.Primes := ⟨p, hp⟩
    have h1 : (twistAtlas A ℓ hℓ).coeff (p ^ k) = (twistAtlas A ℓ hℓ).pp q k :=
      (twistAtlas A ℓ hℓ).coeff_pp q k
    have h2 : A.coeff (p ^ k) = A.pp q k := A.coeff_pp q k
    have h3 : (twistAtlas A ℓ hℓ).pp q k = J((p : ℤ) | ℓ) ^ k * A.pp q k := twistAtlas_pp A hℓ q k
    rw [h1, h2, h3, Nat.cast_pow, jacobiSym.pow_left]
  | zero => simp
  | one => simp
  | coprime a b _ _ hab ha hb =>
    rw [(twistAtlas A ℓ hℓ).coeff_mul hab, A.coeff_mul hab, ha, hb, Nat.cast_mul,
      jacobiSym.mul_left]
    ring

/-- The Euler factor `1 − t z + p z²` does not vanish for `t² ≤ 4p`, `p > 1` and `|z| ≤ 1/p`: its two roots
have absolute value `1/√p`. -/
theorem quad_ne {p t : ℝ} {z : ℂ} (hp : 1 < p) (ht : t ^ 2 ≤ 4 * p) (hz : ‖z‖ ≤ p⁻¹) :
    1 - (t : ℂ) * z + (p : ℂ) * z ^ 2 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, pow_two, Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.one_im,
    Complex.mul_im, Complex.zero_im, zero_mul, sub_zero, add_zero] at hre him
  set x := z.re
  set y := z.im
  have hp0 : 0 < p := by linarith
  have hu : p * p⁻¹ = 1 := mul_inv_cancel₀ hp0.ne'
  have hu1 : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hn : x ^ 2 + y ^ 2 ≤ p⁻¹ ^ 2 := by
    have h1 : ‖z‖ ^ 2 = x * x + y * y := by rw [Complex.sq_norm, Complex.normSq_apply]
    have h2 : ‖z‖ ^ 2 ≤ p⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    nlinarith
  have hpn : p * (x ^ 2 + y ^ 2) < 1 := by
    have : p * (x ^ 2 + y ^ 2) ≤ p * p⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hn hp0.le
    nlinarith
  have hy : y * (2 * p * x - t) = 0 := by linarith
  rcases mul_eq_zero.mp hy with hy0 | hxt
  · rw [hy0] at hre hpn
    have hx2 : p * x ^ 2 < 1 := by nlinarith
    have htx : t * x = 1 + p * x ^ 2 := by linarith
    have hsq : (1 + p * x ^ 2) ^ 2 ≤ 4 * p * x ^ 2 := by
      calc (1 + p * x ^ 2) ^ 2 = (t * x) ^ 2 := by rw [htx]
        _ = t ^ 2 * x ^ 2 := by ring
        _ ≤ 4 * p * x ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith [pow_pos (sub_pos.mpr hx2) 2]
  · have ht' : t = 2 * p * x := by linarith
    rw [ht'] at hre
    nlinarith

/-- `‖q^{−s}‖ ≤ 1/q` for `Re s ≥ 1`. -/
theorem norm_prime_cpow_le (q : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖((q.val : ℂ) ^ (-s))‖ ≤ (q.val : ℝ)⁻¹ := by
  have hp : (1 : ℝ) < q.val := by exact_mod_cast q.2.one_lt
  rw [Complex.norm_natCast_cpow_of_pos q.2.pos, Complex.neg_re, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hp.le (neg_le_neg hs)

/-- **The Euler factors of an atlas do not vanish on `Re s ≥ 1`.** -/
theorem atlas_poly_eval_ne (q : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    (A.poly q).eval₂ (Int.castRingHom ℂ) ((q.val : ℂ) ^ (-s)) ≠ 0 := by
  have hz := norm_prime_cpow_le q hs
  have hp : (1 : ℝ) < q.val := by exact_mod_cast q.2.one_lt
  set z := (q.val : ℂ) ^ (-s)
  simp only [Atlas.poly, eval₂_add, eval₂_sub, eval₂_one, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow,
    Int.coe_castRingHom]
  by_cases hg : A.good q
  · have hd : A.det q = q.val := by simp [Atlas.det, hg]
    rw [hd]
    have h := quad_ne (t := (A.trace q : ℝ)) hp (by exact_mod_cast A.hasse q) hz
    push_cast at h ⊢
    exact h
  · have hd : A.det q = 0 := by simp [Atlas.det, hg]
    rw [hd, Int.cast_zero, zero_mul, add_zero]
    intro h
    have h1 : (A.trace q : ℂ) * z = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_mul, norm_one, Complex.norm_intCast] at h2
    have hb : |(A.trace q : ℝ)| ≤ 1 := by exact_mod_cast A.bad q hg
    have hz1 : ‖z‖ < 1 := hz.trans_lt (inv_lt_one_of_one_lt₀ hp)
    have : |(A.trace q : ℝ)| * ‖z‖ < 1 := by
      calc |(A.trace q : ℝ)| * ‖z‖ ≤ 1 * ‖z‖ :=
            mul_le_mul_of_nonneg_right hb (norm_nonneg z)
        _ < 1 := by rw [one_mul]; exact hz1
    linarith

/-- The Euler factors of a polynomial in `q^{−s}` are entire in `s`. -/
theorem differentiable_eval₂_cpow (P : ℤ[X]) (q : Nat.Primes) :
    Differentiable ℂ (fun s : ℂ => P.eval₂ (Int.castRingHom ℂ) ((q.val : ℂ) ^ (-s))) := by
  have hq : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  simp_rw [eval₂_eq_eval_map]
  exact (Polynomial.differentiable _).comp (differentiable_id.neg.const_cpow (Or.inl hq))

/-! ### The atlas of `E_{−1}` -/

variable {A}

/-- If an atlas matches the Euler factors of `E_{−1}`, every prime `q ≥ 5` is good for it, with the trace of
Frobenius of `E_{−1}`. -/
theorem atlas_neg_one (hA : ∀ q : Nat.Primes, HW.lp (curve (-1)) q = A.poly q) (q : Nat.Primes)
    (h2 : q.val ≠ 2) (h3 : q.val ≠ 3) :
    A.good q ∧ A.trace q = EC.curveTrace (model (-1)) q := by
  have h := hA q
  rw [lp_curve_neg_one q h2 h3, Atlas.poly] at h
  have ht := congrArg (fun f : ℤ[X] => f.coeff 1) h
  have hd := congrArg (fun f : ℤ[X] => f.coeff 2) h
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_one, coeff_X, coeff_X_pow] at ht hd
  norm_num at ht hd
  refine ⟨?_, ht.symm⟩
  by_contra hg
  have : A.det q = 0 := by simp [Atlas.det, hg]
  rw [this] at hd
  exact q.2.ne_zero (by exact_mod_cast hd)

/-- A level of an atlas matching `E_{−1}` has no prime factor other than `2` and `3`. -/
theorem level_eq (hA : ∀ q : Nat.Primes, HW.lp (curve (-1)) q = A.poly q) {N : ℕ}
    (hN : A.StrongAt N) : N = 2 ^ N.factorization 2 * 3 ^ N.factorization 3 := by
  have hN0 : N ≠ 0 := hN.pos.ne'
  have hsupp : N.factorization.support ⊆ {2, 3} := by
    intro p hp
    rw [Nat.support_factorization] at hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_contra hne
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    have hg := (atlas_neg_one hA ⟨p, hpp⟩ hne.1 hne.2).1
    have h0 := (hN.good ⟨p, hpp⟩).mp hg
    exact (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])) h0
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN0]
  rw [Finsupp.prod_of_support_subset _ hsupp _ (fun _ _ => pow_zero _),
    Finset.prod_pair (by norm_num)]

/-- **The twist of the atlas of `E_{−1}` by `J(· | ℓ)` has the Euler factor of `E_ℓ` at every prime
`q ∤ 6ℓ`**, for `ℓ ≡ 3 (mod 4)`. -/
theorem lp_curve_eq_twist (hA : ∀ q : Nat.Primes, HW.lp (curve (-1)) q = A.poly q)
    (h4 : ℓ % 4 = 3) (q : Nat.Primes) (h2 : q.val ≠ 2) (h3 : q.val ≠ 3) (hq : ¬q.val ∣ ℓ) :
    HW.lp (curve (ℓ : ℚ)) q = (twistAtlas A ℓ hℓ).poly q := by
  obtain ⟨hg, ht⟩ := atlas_neg_one hA q h2 h3
  rw [lp_curve ℓ q h2 h3 hq, Atlas.poly, twistAtlas_trace, twistAtlas_det A hℓ q hq, ← ht,
    legendreSym_neg_eq_jacobiSym h4 q.val h2]
  simp [Atlas.det, hg]

end ZInQ.Bridge.RootNumber
