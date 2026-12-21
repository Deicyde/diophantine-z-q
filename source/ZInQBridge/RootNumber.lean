import ZInQBridge.Headline
import OAI.NumberTheory.BSD.RADCOM
import OAI.NumberTheory.RankCircuits.LT.Coda

/-!
# The headline from a zero of `L(E_ℓ, s)` at `s = 1`

`ZInQ.Bridge.headline_of_casselsTateSquare` has one hypothesis, the Cassels–Tate input of the manuscript's
Lemma 5.4. The proof uses it for one thing: a rational point of infinite order on each curve
`E_ℓ : y² = x(x − ℓ)(x + 3ℓ)` whose explicit 2-Selmer system `PoleRC.SelM ℓ` has 8 elements. This file gets
that point from the `L`-function instead.

OpenAI's theorem on the rank has two halves, and one of them makes points: if the entire `L`-function of an
elliptic curve `E` over `ℚ` vanishes to order at least `m` at `s = 1`, then `E(ℚ)` has `m` points that are
independent modulo torsion (`OAI.NumberTheory.BSD.RADCOM.independent`). With `m = 1`: if `L(E, 1) = 0`, then
`E(ℚ)` has a point of infinite order. So the headline follows from

* `VanishingAtOneCurves`: `L(E_ℓ, 1) = 0` for the positive squarefree `ℓ ≡ 11 (mod 12)` with `#SelM ℓ = 8`,
  stated with Mathlib's `E.LSeries` as the kernel's `AnalyticRankOne` is (`headline_of_vanishing`).

Two statements give `VanishingAtOneCurves`:

* the hypothesis of `headline_of_casselsTateSquare` (`vanishingAtOneCurves_of_casselsTateSquare`): Lemma 5.4
  gives Selmer corank one, and Theorem 5.3, which this package proves, gives analytic rank one;
* `RootNumberNegOneCurves` (`vanishingAtOneCurves_of_rootNumber`): the functional equation of `L(E_ℓ, s)` has
  sign `−1`. openai/math proves the functional equation `Λ(2 − s) = w Λ(s)` with `w = 1 ∨ w = −1` for every
  elliptic curve over `ℚ` (`OAI.NumberTheory.RankCircuits.HW.IsCompletion`, from
  `OAI.NumberTheory.RankCircuits.LT.modularity`), and does not say which sign a curve has. If `w = −1`, then
  `Λ(1) = 0`, so `L(E, 1) = 0`.

`ZInQBridge.RootNumber.Sign` proves `RootNumberNegOneCurves` by twisting the modular form of
`E_{−1}` and determining its sign on two curves of rank one. It then applies `headline_of_rootNumber`
to obtain `ZInQ.Bridge.headline` without a hypothesis. Every admissible `E_ℓ` gets a point of infinite
order. The two calibration curves use the kernel's 2-Selmer count.
-/

namespace ZInQ.Bridge

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower OAI.NumberTheory

/-- **`L(E, 1) = 0`**, in the convention of the kernel's `ZInQ.Manuscript.AnalyticRankOne`: some entire
function agrees with Mathlib's `L`-series of `E` on `Re s > 3/2` and vanishes at `s = 1`. Such a function is
unique (identity theorem), so this does not depend on the choice. -/
def VanishesAtOne (E : WeierstrassCurve ℚ) : Prop :=
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ s : ℂ, 3 / 2 < s.re → F s = E.LSeries s) ∧ F 1 = 0

/-- **`L(E_ℓ, 1) = 0` at the curves of Lemma 5.4**: for positive squarefree `ℓ ≡ 11 (mod 12)` whose
explicit 2-Selmer system has 8 elements, the `L`-function of `E_ℓ : y² = x(x − ℓ)(x + 3ℓ)` vanishes at
`s = 1`. -/
def VanishingAtOneCurves : Prop :=
  ∀ ℓ : ℕ, 0 < ℓ → Squarefree ℓ → ℓ % 12 = 11 → (PoleRC.SelM ℓ).ncard = 8 → VanishesAtOne (curve ℓ)

/-- **The functional equation of `L(E_ℓ, s)` has sign `−1`**, for positive squarefree `ℓ ≡ 11 (mod 12)`:
some completed `L`-function `Λ` of `E_ℓ`, in the sense of `OAI.NumberTheory.RankCircuits.HW.IsCompletion`
(entire, equal to `N^(s/2) (2π)^(−s) Γ(s) L(s)` for `Re s > 0` and some level `N`, with a functional equation
of sign `1` or `−1`), satisfies `Λ(2 − s) = −Λ(s)`. Level and sign are determined by `L`, so this is the
statement that the root number of `E_ℓ` is `−1`. -/
def RootNumberNegOneCurves : Prop :=
  ∀ ℓ : ℕ, 0 < ℓ → Squarefree ℓ → ℓ % 12 = 11 →
    ∃ L Λ : ℂ → ℂ, RankCircuits.HW.IsCompletion (curve (ℓ : ℚ)) L Λ ∧ ∀ s : ℂ, Λ (2 - s) = -Λ s

/-- Analytic rank one, in the kernel's sense, gives a zero at `s = 1`. -/
theorem vanishesAtOne_of_analyticRankOne {E : WeierstrassCurve ℚ} (h : AnalyticRankOne E) :
    VanishesAtOne E := by
  obtain ⟨F, hF, hFs, hord⟩ := h
  refine ⟨F, hF, hFs, ?_⟩
  by_contra h1
  have h0 : analyticOrderAt F 1 = 0 := (hF.analyticAt 1).analyticOrderAt_eq_zero.mpr h1
  rw [hord] at h0
  exact one_ne_zero h0

/-- An entire function that agrees with Mathlib's `L`-series of `E` on `Re s > 3/2` is the `L`-function of
`E` in OpenAI's sense, the entire continuation of the Euler product: OpenAI's `L`-function exists and agrees
with the `L`-series there (`lSeries_eq`). -/
theorem isLFunction_of_eq_lSeries (E : WeierstrassCurve ℚ) [E.IsElliptic] {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hFs : ∀ s : ℂ, 3 / 2 < s.re → F s = E.LSeries s) :
    EllipticRank.IsLFunction E F := by
  obtain ⟨⟨L, hL, -⟩, -⟩ := BSD.RADCOM.main E inferInstance
  refine ⟨hF, fun s hs => ?_⟩
  rw [hFs s hs, ← lSeries_eq E hL s hs]
  exact hL.2 s hs

/-- **A zero of the `L`-function at `s = 1` gives a rational point of infinite order.** This is OpenAI's
theorem `OAI.NumberTheory.BSD.RADCOM.independent` for one point. -/
theorem exists_not_isOfFinAddOrder_of_vanishesAtOne (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h : VanishesAtOne E) : ∃ P : E.toAffine.Point, ¬ IsOfFinAddOrder P := by
  obtain ⟨F, hF, hFs, h1⟩ := h
  have hord : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt F 1 := by
    rw [Nat.cast_one, Order.one_le_iff_ne_zero]
    intro h0
    exact ((hF.analyticAt 1).analyticOrderAt_eq_zero.mp h0) h1
  obtain ⟨P, hP⟩ := BSD.RADCOM.independent E inferInstance F (isLFunction_of_eq_lSeries E hF hFs) 1 hord
  refine ⟨P 0, fun hfin => ?_⟩
  have h := hP (fun _ => 1) (by simpa using hfin)
  exact one_ne_zero (congrFun h 0)

/-- **Sign `−1` forces a zero at the centre**: `Λ(1) = −Λ(1)`, and `Λ` and `L` have the same zeros in
`Re s > 0` (`OAI.NumberTheory.RankCircuits.HW.IsCompletion.zero_iff`). -/
theorem vanishesAtOne_of_sign {E : WeierstrassCurve ℚ} [E.IsElliptic] {L Λ : ℂ → ℂ}
    (h : RankCircuits.HW.IsCompletion E L Λ) (hs : ∀ s : ℂ, Λ (2 - s) = -Λ s) : VanishesAtOne E := by
  have h1 : Λ 1 = 0 := by
    have h2 : Λ (2 - 1) = -Λ 1 := hs 1
    have h3 : (2 : ℂ) - 1 = 1 := by norm_num
    rw [h3] at h2
    linear_combination (1 / 2 : ℂ) * h2
  exact ⟨L, h.1.1, lSeries_eq E (L := L) ⟨h.1.1, h.1.2⟩, (h.zero_iff (by norm_num)).mp h1⟩

/-- The sign statement gives the zeros, at every `E_ℓ`. -/
theorem vanishingAtOneCurves_of_rootNumber (hW : RootNumberNegOneCurves) : VanishingAtOneCurves := by
  intro ℓ hℓ hsf h12 _
  have := curve_isElliptic (ℓ := (ℓ : ℚ)) (by exact_mod_cast hℓ.ne')
  obtain ⟨L, Λ, hc, hs⟩ := hW ℓ hℓ hsf h12
  exact vanishesAtOne_of_sign hc hs

/-- **The Cassels–Tate square property of the curves `E_ℓ` gives the zeros**: Lemma 5.4
(`PoleS12.lemma54At_of_casselsTate`) gives `corank_{ℤ₂} Sel_{2^∞}(E_ℓ/ℚ) = 1` where `#SelM ℓ = 8`, and
Theorem 5.3 (`restrictedConverseGenuine`) turns that into analytic rank one. So `VanishingAtOneCurves` is
implied by the hypothesis of `headline_of_casselsTateSquare`. -/
theorem vanishingAtOneCurves_of_casselsTateSquare (hCT : PoleS12.CasselsTateSquareCurves) :
    VanishingAtOneCurves := fun ℓ hℓ hsf h12 h8 =>
  vanishesAtOne_of_analyticRankOne
    (restrictedConverseGenuine ℓ hℓ hsf h12 (PoleS12.lemma54At_of_casselsTate hCT ℓ hℓ hsf h12 h8))

/-- **`CR_M` from the zeros of `L(E_ℓ, s)` at `s = 1`**: the point of infinite order above, then the
kernel's complete 2-descent (`PoleRC.descentGlueM`) and Mordell's theorem at `E_ℓ` (`PoleRC.mordellWeilM`),
as in `crm_of_casselsTateSquare`. -/
theorem crm_of_vanishing (hV : VanishingAtOneCurves) : PoleRC.CRM :=
  fun ℓ hℓ hsf h12 h8 β hβ => by
    have := curve_isElliptic (ℓ := (ℓ : ℚ)) (by exact_mod_cast hℓ.ne')
    exact PoleRC.descentGlueM ℓ hℓ hsf h12 (PoleRC.mordellWeilM ℓ hℓ hsf h12)
      (exists_not_isOfFinAddOrder_of_vanishesAtOne _ (hV ℓ hℓ hsf h12 h8)) h8 (β, 1) hβ

/-- **Theorem 5.2 of the manuscript, from the zeros of `L(E_ℓ, s)` at `s = 1`.** -/
theorem poleCompleteness_of_vanishing (hV : VanishingAtOneCurves) : ZInQ.PoleCompleteness :=
  PoleRC.poleCompleteness_of_crm (crm_of_vanishing hV) PoleS12.simultaneousConstruction

/-- **`ℤ` is a Diophantine subset of `ℚ`, given `L(E_ℓ, 1) = 0` at the curves of Lemma 5.4**: the positive
squarefree `ℓ ≡ 11 (mod 12)` whose explicit 2-Selmer system has 8 elements. -/
theorem headline_of_vanishing (hV : VanishingAtOneCurves) : ZInQ.Headline :=
  ZInQ.headline_of_sixContactMinExists_poleCompleteness sixContactMinExists
    (poleCompleteness_of_vanishing hV)

/-- **`ℤ` is a Diophantine subset of `ℚ`, given that the functional equation of `L(E_ℓ, s)` has sign `−1`**
for every positive squarefree `ℓ ≡ 11 (mod 12)`. -/
theorem headline_of_rootNumber (hW : RootNumberNegOneCurves) : ZInQ.Headline :=
  headline_of_vanishing (vanishingAtOneCurves_of_rootNumber hW)

/-- `headline_of_casselsTateSquare` is a case of `headline_of_vanishing`. -/
example (hCT : PoleS12.CasselsTateSquareCurves) : ZInQ.Headline :=
  headline_of_vanishing (vanishingAtOneCurves_of_casselsTateSquare hCT)

end ZInQ.Bridge
