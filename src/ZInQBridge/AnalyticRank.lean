import ZInQKernel.Hypotheses.PoleManuscript
import OAI.NumberTheory.BSD.RADCOM
import OAI.NumberTheory.RankCircuits.LT.Coda
import OAI.NumberTheory.RankCircuits.XL.Classic.Song
import OAI.NumberTheory.Transcendence.Modularity.GalEC.EulerProof

/-!
# From Mordell–Weil rank one to analytic rank one, by OpenAI's Birch–Swinnerton-Dyer theorem

`OAI.NumberTheory.BSD.RADCOM.main` (openai/math, `lean/OAI/NumberTheory/BSD/RADCOM.lean`) proves, for
every elliptic curve `E` over `ℚ`, that the Euler product of `E` has a unique entire continuation `L`
and that `ord_{s=1} L = rank E(ℚ)`. This file turns that into the project's `AnalyticRankOne`
(`ZInQKernel/Hypotheses/PoleManuscript.lean`) for curves of Mordell–Weil rank one, and so reduces
Theorem 5.3 of the manuscript (`RestrictedConverse`) to the algebraic statement that Selmer corank one
gives Mordell–Weil rank one.

The two lemmas `atlas_coeff` and `lSeries_eq` are copied from `lean/OAI/NumberTheory/BSD/WeakBSD.lean` of
openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2), where they are private. That file carries the
notice "Copyright 2026 The Formal Conjectures Authors. Licensed under the Apache License, Version 2.0 [...]
This file was modified."; the two lemmas are unchanged here apart from losing `private`.
-/

namespace ZInQ.Bridge

open OAI.NumberTheory OAI.NumberTheory.BSD OAI.NumberTheory.RankCircuits.XL.Classic
  OAI.NumberTheory.Transcendence.Modularity

/-- The matching local polynomials determine all coefficients of Mathlib's L-series.
Copied from openai/math, `OAI/NumberTheory/BSD/WeakBSD.lean`. -/
theorem atlas_coeff (E : WeierstrassCurve ℚ) [E.IsElliptic] (A : Atlas)
    (hp : ∀ q : Nat.Primes, (E.baseChange ℚ_[q]).localPolynomial ℤ_[q] = A.poly q)
    (n : ℕ) : E.LFunction n = A.coeff n := by
  have hpair (q : Nat.Primes) : EC.pair E q = (A.trace q, A.det q) := by
    have h := hp q
    rw [EC.localPolynomial_eq, Atlas.poly] at h
    have ht := congrArg (fun f : Polynomial ℤ => f.coeff 1) h
    have hd := congrArg (fun f : Polynomial ℤ => f.coeff 2) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] at ht hd
    exact Prod.ext (by simpa [EC.pair] using ht) (by simpa [EC.pair] using hd)
  have he : (⟨A.coeff, A.coeff_zero⟩ : ArithmeticFunction ℤ) = euler A.trace A.det := by
    refine (eq_euler_iff ..).2 ⟨A.coeff_one, ?_⟩
    intro q m
    simp only [ArithmeticFunction.coe_mk, A.coeff_rec q m, mul_ite, mul_zero, sub_add_cancel]
  rw [EC.LFunction_eq]
  simp only [hpair]
  exact congrArg (fun f : ArithmeticFunction ℤ => f n) he.symm

/-- OpenAI's L-function of `E` is Mathlib's `E.LSeries` on `Re s > 3/2`.
Copied from openai/math, `OAI/NumberTheory/BSD/WeakBSD.lean`. -/
theorem lSeries_eq (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {L : ℂ → ℂ} (hL : EllipticRank.IsLFunction E L) (s : ℂ) (hs : 3 / 2 < s.re) :
    L s = E.LSeries s := by
  obtain ⟨A, _, hp⟩ := RankCircuits.LT.modularity E inferInstance
  apply (hL.2 s hs).unique
  change HasProd (EllipticRank.localFactor E s) (LSeries (fun n => (E.LFunction n : ℂ)) s)
  unfold EllipticRank.localFactor
  simp_rw [hp, atlas_coeff E A hp]
  exact A.euler hs

/-- **Rank one gives analytic rank one.** An elliptic curve over `ℚ` whose Mordell–Weil group has
rank one has `ord_{s=1} L(E, s) = 1`, in the project's sense: an entire function agreeing with
Mathlib's `E.LSeries` on `Re s > 3/2` and vanishing to order exactly one at `s = 1`. -/
theorem analyticRankOne_of_rank_eq_one (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h : Module.rank ℤ E.toAffine.Point = 1) : ZInQ.Manuscript.AnalyticRankOne E := by
  obtain ⟨hex, hrank⟩ := RADCOM.main E inferInstance
  obtain ⟨L, hL, _⟩ := hex
  obtain ⟨a, ha, hr⟩ := hrank L hL
  refine ⟨L, hL.1, lSeries_eq E hL, ?_⟩
  change Module.rank ℤ E.toAffine.Point = (a : Cardinal) at hr
  have ha1 : a = 1 := by exact_mod_cast hr.symm.trans h
  rw [ha, ha1]; rfl

/-- `E_ℓ` is an elliptic curve for `ℓ ≠ 0`: `Δ(E_ℓ) = 2304 ℓ⁶`. -/
theorem curve_isElliptic {ℓ : ℚ} (hℓ : ℓ ≠ 0) : (ZInQ.Manuscript.curve ℓ).IsElliptic :=
  ⟨by rw [ZInQ.Manuscript.curve_Δ]; exact (mul_ne_zero (by norm_num) (pow_ne_zero 6 hℓ)).isUnit⟩

/-- **Theorem 5.3 reduced to its algebraic half.** If, for the curves `E_ℓ` of Theorem 5.3, the Selmer
condition `P` gives Mordell–Weil rank one, then `RestrictedConverse P` holds. The analytic half is
OpenAI's theorem. -/
theorem restrictedConverse_of_rank (P : WeierstrassCurve ℚ → Prop)
    (hP : ∀ ℓ : ℕ, 0 < ℓ → Squarefree ℓ → ℓ % 12 = 11 → P (ZInQ.Manuscript.curve ℓ) →
      Module.rank ℤ (ZInQ.Manuscript.curve ℓ).toAffine.Point = 1) :
    ZInQ.Manuscript.RestrictedConverse P := by
  intro ℓ hpos hsq hmod hSel
  have := curve_isElliptic (ℓ := (ℓ : ℚ)) (by exact_mod_cast hpos.ne')
  exact analyticRankOne_of_rank_eq_one _ (hP ℓ hpos hsq hmod hSel)

end ZInQ.Bridge
