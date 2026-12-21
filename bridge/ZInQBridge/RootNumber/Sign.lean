import ZInQBridge.RootNumber
import ZInQBridge.RootNumber.TwistFE
import ZInQBridge.RootNumber.Rigidity
import ZInQBridge.RootNumber.RankOne
import ZInQBridge.RootNumber.Calibration
import OAI.NumberTheory.EllipticRank

/-!
# The sign of the functional equation of `L(E_ℓ, s)`, and the headline

For positive squarefree `ℓ ≡ 11 (mod 12)`, `E_ℓ : y² = x(x − ℓ)(x + 3ℓ)` is the quadratic twist of
`E_{−1} : y² = x(x + 1)(x − 3)` by `ℚ(√−ℓ)`. The proof that the functional equation of `L(E_ℓ, s)` has sign `−1`:

1. OpenAI's modularity theorem (`OAI.NumberTheory.RankCircuits.LT.modularity`) gives, once and for all, Euler data
   `A` of `E_{−1}`, a level `N`, a cusp form `f` on `Γ₀(N)` with the coefficients of `A`, and its Fricke sign `w`
   (`f | W_N = −w f`). The level is `2^a 3^b` (`level_eq`), so it is prime to `ℓ`.
2. The twist of `f` by `J(· | ℓ)` gives an `L`-function with the Euler factors of `twistAtlas A ℓ` and a functional
   equation of sign `w J(−N | ℓ) = −w J(2 | ℓ)^a` (`exists_twist_completion`, `jacobiSym_neg_two_pow_mul_three_pow`).
3. These Euler factors are those of `E_ℓ` at every prime `q ∤ 6ℓ` (`lp_curve_eq_twist`), and both sets of local polynomials are
   nonzero on `Re s ≥ 1`. Thus any completion of `L(E_ℓ, s)` has the same sign (`sign_eq_of_eulerFactors_eq`): the sign of `E_ℓ` is `−w J(2 | ℓ)^a`
   (`sign_curve_eq`).
4. `E_959` and `E_1139` have rank one (`rank_curve_959`, `rank_curve_1139`), so their sign is `−1`
   (`functionalEquation_neg_of_rank_one`). As `J(2 | 959) = 1` and `J(2 | 1139) = −1`, this gives `w = 1` and
   `(−1)^a = 1`, and then the sign `−J(2 | ℓ)^a` is `−1` for every `ℓ`.

The result is `ZInQ.Bridge.rootNumberNegOneCurves : ZInQ.Bridge.RootNumberNegOneCurves`, and with
`ZInQ.Bridge.headline_of_rootNumber` the headline `ZInQ.Bridge.headline : ZInQ.Headline`, with no hypothesis.
-/

namespace ZInQ.Bridge.RootNumber

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL.Classic ZInQ.Manuscript
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)
open CongruenceSubgroup
open scoped NumberTheorySymbols UpperHalfPlane

attribute [local instance] HW.pFact

/-- A completed `L`-function of an elliptic curve over `ℚ` does not vanish at `s = 2`: there the archimedean factor
is not zero, and `L(E, 2) ≠ 0` by OpenAI's theorem `OAI.NumberTheory.EllipticRank.upper`. -/
theorem completion_two_ne_zero (E : WeierstrassCurve ℚ) [hE : E.IsElliptic] {L Λ : ℂ → ℂ}
    (h : HW.IsCompletion E L Λ) : Λ 2 ≠ 0 := by
  obtain ⟨hLF, -, ⟨N, hN, hc⟩, -⟩ := h
  have hL2 : L 2 ≠ 0 :=
    ((OAI.NumberTheory.EllipticRank.upper E hE).2 L ⟨hLF.1, hLF.2⟩).1 2 (by norm_num)
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  rw [hc 2 (by norm_num)]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hL2
  · rw [Complex.cpow_def_of_ne_zero hN']
    exact Complex.exp_ne_zero _
  · rw [Complex.cpow_def_of_ne_zero hπ]
    exact Complex.exp_ne_zero _
  · exact Complex.Gamma_ne_zero_of_re_pos (by norm_num)

/-- **The sign of `E_ℓ` is the sign of `E_{−1}` times `J(−N | ℓ)`.** Let `A` be Euler data of `E_{−1}` with a
level `N`, a cusp form `f` on `Γ₀(N)` with the coefficients of `A`, and `f | W_N = −w f`. For positive squarefree
`ℓ ≡ 11 (mod 12)`, every completed `L`-function of `E_ℓ` has the sign `w J(−N | ℓ)`. -/
theorem sign_curve_eq {A : Atlas} (hA : ∀ q : Nat.Primes, HW.lp (curve (-1)) q = A.poly q)
    {N : ℕ} (hN : A.StrongAt N) {f : CuspForm (Gamma0 N) 2} (hf : Score f A.tune) {w : ℂ}
    (hw : w ≠ 0) (he : fricke N f = -w • (f : ℍ → ℂ)) {ℓ : ℕ} (hℓ : 0 < ℓ) (hsf : Squarefree ℓ)
    (h12 : ℓ % 12 = 11) {L Λ : ℂ → ℂ} (hc : HW.IsCompletion (curve (ℓ : ℚ)) L Λ) {w₁ : ℂ}
    (hw₁ : ∀ s : ℂ, Λ (2 - s) = w₁ * Λ s) :
    w₁ = w * ((J(-(N : ℤ) | ℓ) : ℤ) : ℂ) := by
  have hodd : Odd ℓ := Nat.odd_iff.mpr (by omega)
  have h4 : ℓ % 4 = 3 := by omega
  have hcop : Nat.Coprime N ℓ := by
    rw [level_eq hA hN]
    refine Nat.Coprime.mul_left (Nat.Coprime.pow_left _ ?_) (Nat.Coprime.pow_left _ ?_)
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)
  have hell : (curve (ℓ : ℚ)).IsElliptic := curve_isElliptic (by exact_mod_cast hℓ.ne')
  have hnz := completion_two_ne_zero (curve (ℓ : ℚ)) hc
  obtain ⟨A₁, -, hA₁⟩ := LT.modularity (curve (ℓ : ℚ)) hell
  obtain ⟨L₂, Λ₂, hL₂, hΛ₂, hc₂, hw₂, hE₂⟩ :=
    exists_twist_completion hN.pos hf hw he hℓ hsf hodd hcop
  obtain ⟨⟨hL, hE⟩, hΛ, ⟨N₁, hN₁, hc₁⟩, -⟩ := hc
  have hagree : ∀ᶠ q : Nat.Primes in Filter.cofinite,
      (fun s : ℂ => (HW.lp (curve (ℓ : ℚ)) q).eval₂ (Int.castRingHom ℂ) ((q.val : ℂ) ^ (-s))) =
        fun s : ℂ => ((twistAtlas A ℓ hℓ).poly q).eval₂ (Int.castRingHom ℂ) ((q.val : ℂ) ^ (-s)) := by
    filter_upwards [HW.eventually_large (6 * ℓ)] with q hq
    have h2 : q.val ≠ 2 := by omega
    have h3 : q.val ≠ 3 := by omega
    have hd : ¬q.val ∣ ℓ := fun hd => by
      have := Nat.le_of_dvd hℓ hd
      omega
    rw [lp_curve_eq_twist hℓ hA h4 q h2 h3 hd]
  refine sign_eq_of_eulerFactors_eq
    (P₁ := fun q s => (HW.lp (curve (ℓ : ℚ)) q).eval₂ (Int.castRingHom ℂ) ((q.val : ℂ) ^ (-s)))
    (P₂ := fun q s => ((twistAtlas A ℓ hℓ).poly q).eval₂ (Int.castRingHom ℂ) ((q.val : ℂ) ^ (-s)))
    hL hL₂ hΛ hΛ₂ hN₁ (Nat.mul_pos hN.pos (pow_pos hℓ 2)) hc₁ hc₂ hw₁ hw₂ hE hE₂
    (fun q => differentiable_eval₂_cpow _ q) (fun q => differentiable_eval₂_cpow _ q)
    (fun q s hs => ?_) (fun q s hs => atlas_poly_eval_ne _ q hs) hagree ⟨2, hnz⟩
  show (HW.lp (curve (ℓ : ℚ)) q).eval₂ (Int.castRingHom ℂ) ((q.val : ℂ) ^ (-s)) ≠ 0
  rw [show HW.lp (curve (ℓ : ℚ)) q = A₁.poly q from hA₁ q]
  exact atlas_poly_eval_ne A₁ q hs

end ZInQ.Bridge.RootNumber

namespace ZInQ.Bridge

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL.Classic ZInQ.Manuscript
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)
open ZInQ.Bridge.RootNumber
open scoped NumberTheorySymbols UpperHalfPlane

/-- **The functional equation of `L(E_ℓ, s)` has sign `−1`** for every positive squarefree `ℓ ≡ 11 (mod 12)`:
the twist of `E_{−1}` gives the sign `−w J(2 | ℓ)^a` (`sign_curve_eq`), and the two curves `E_959` and `E_1139` of
rank one fix `w = 1` and `(−1)^a = 1`. -/
theorem rootNumberNegOneCurves : RootNumberNegOneCurves := by
  -- the Euler data of `E_{−1}`, a level, a cusp form and its Fricke sign, fixed once
  obtain ⟨A, ⟨N, hN⟩, hA⟩ := LT.modularity (curve (-1)) (curve_isElliptic (by norm_num))
  obtain ⟨f, hf, hfr⟩ := hN.cusp
  obtain ⟨w, hw, he⟩ : ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ fricke N f = -w • (f : ℍ → ℂ) := by
    rcases hfr with h | h
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
  have hw0 : w ≠ 0 := by
    rcases hw with rfl | rfl <;> norm_num
  have hNZ : (N : ℤ) = 2 ^ N.factorization 2 * 3 ^ N.factorization 3 := by
    exact_mod_cast level_eq hA hN
  -- every curve `E_ℓ` has a completed `L`-function
  have hcomp : ∀ ℓ : ℕ, 0 < ℓ → ∃ L Λ : ℂ → ℂ, HW.IsCompletion (curve (ℓ : ℚ)) L Λ := fun ℓ hℓ =>
    LT.modularity.completion (curve (ℓ : ℚ)) (curve_isElliptic (by exact_mod_cast hℓ.ne'))
  -- the sign of `E_ℓ` is `−w J(2 | ℓ)^a`
  have hsign : ∀ ℓ : ℕ, 0 < ℓ → Squarefree ℓ → ℓ % 12 = 11 → ∀ {L Λ : ℂ → ℂ},
      HW.IsCompletion (curve (ℓ : ℚ)) L Λ → ∀ {w₁ : ℂ}, (∀ s : ℂ, Λ (2 - s) = w₁ * Λ s) →
        w₁ = -(w * ((J(2 | ℓ) : ℤ) : ℂ) ^ N.factorization 2) := by
    intro ℓ hℓ hsf h12 L Λ hc w₁ hw₁
    rw [sign_curve_eq hA hN hf hw0 he hℓ hsf h12 hc hw₁, hNZ,
      jacobiSym_neg_two_pow_mul_three_pow h12]
    push_cast
    ring
  -- at a curve of rank one the sign is `−1`
  have hrank : ∀ ℓ : ℕ, 0 < ℓ → Squarefree ℓ → ℓ % 12 = 11 →
      Module.rank ℤ (curve (ℓ : ℚ)).toAffine.Point = 1 →
        -(w * ((J(2 | ℓ) : ℤ) : ℂ) ^ N.factorization 2) = -1 := by
    intro ℓ hℓ hsf h12 hr
    have hell : (curve (ℓ : ℚ)).IsElliptic := curve_isElliptic (by exact_mod_cast hℓ.ne')
    obtain ⟨L, Λ, hc⟩ := hcomp ℓ hℓ
    obtain ⟨w₁, -, hw₁⟩ := hc.2.2.2
    have hneg := functionalEquation_neg_of_rank_one (curve (ℓ : ℚ)) hr hc
    have h2 := completion_two_ne_zero (curve (ℓ : ℚ)) hc
    have hw₁' : w₁ = -1 := by
      have h := (hw₁ 2).symm.trans (hneg 2)
      have h' : (w₁ + 1) * Λ 2 = 0 := by linear_combination h
      rcases mul_eq_zero.mp h' with h0 | h0
      · linear_combination h0
      · exact absurd h0 h2
    rw [← hsign ℓ hℓ hsf h12 hc hw₁, hw₁']
  have sf959 : Squarefree (959 : ℕ) := by
    rw [show (959 : ℕ) = 137 * 7 by norm_num]
    exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.Prime.prime (by norm_num)).squarefree,
      (Nat.Prime.prime (by norm_num)).squarefree⟩
  have sf1139 : Squarefree (1139 : ℕ) := by
    rw [show (1139 : ℕ) = 17 * 67 by norm_num]
    exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.Prime.prime (by norm_num)).squarefree,
      (Nat.Prime.prime (by norm_num)).squarefree⟩
  have h959 := hrank 959 (by norm_num) sf959 (by norm_num) rank_curve_959
  have h1139 := hrank 1139 (by norm_num) sf1139 (by norm_num) rank_curve_1139
  rw [jacobiSym_two_959] at h959
  rw [jacobiSym_two_1139] at h1139
  have hw1 : w = 1 := by simpa using h959
  have ha : (-1 : ℂ) ^ N.factorization 2 = 1 := by
    rw [hw1] at h1139
    push_cast at h1139
    linear_combination -h1139
  -- every curve
  intro ℓ hℓ hsf h12
  obtain ⟨L, Λ, hc⟩ := hcomp ℓ hℓ
  obtain ⟨w₁, -, hw₁⟩ := hc.2.2.2
  refine ⟨L, Λ, hc, fun s => ?_⟩
  rw [hw₁ s, hsign ℓ hℓ hsf h12 hc hw₁, hw1]
  rcases jacobiSym_two_eq_one_or (Nat.odd_iff.mpr (by omega) : Odd ℓ) with hJ | hJ <;>
    rw [hJ] <;> push_cast <;> simp [ha]

/-- **`ℤ` is a Diophantine subset of `ℚ`** (`ZInQ.Headline`), with no hypothesis: the functional equation of
`L(E_ℓ, s)` has sign `−1` for all positive squarefree `ℓ ≡ 11 (mod 12)` (`rootNumberNegOneCurves`), so `L(E_ℓ, 1) = 0` there, and
`headline_of_rootNumber` concludes. -/
theorem headline : ZInQ.Headline :=
  headline_of_rootNumber rootNumberNegOneCurves

end ZInQ.Bridge
