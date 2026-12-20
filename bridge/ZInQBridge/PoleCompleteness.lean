import ZInQBridge.RestrictedConverse
import ZInQKernel.Contrib.OneProof.SilvermanPointHyp
import ZInQKernel.Contrib.OneProof.CasselsIV.Glue

/-!
# Theorem 5.2 of the manuscript (pole completeness), with one input left

`ZInQ.PoleCompleteness` is the hypothesis PC of the kernel's main theorems. `ZInQ.OneProof.frozenTarget`
derives it from five open statements: Theorem 5.3 (`hRC`), Cassels's Theorem 1.1 of 1962 (`hCT`) and three
printed inputs that give a point of infinite order on each curve `E_ℓ : y² = x(x − ℓ)(x + 3ℓ)` of analytic
rank one (Ligozat's newform of level 24, Gross–Zagier's Theorem (7.3), Atkin–Li's theorem on twists).

With the finiteness of `Ш` that OpenAI proved, four of the five are not needed. The kernel's proof uses them
for one thing: a rational point of infinite order on `E_ℓ`, at the curves where Lemma 5.4 has already given
`corank_{ℤ₂} Sel_{2^∞}(E_ℓ/ℚ) = 1`. The manuscript gets the point through the `L`-function: Theorem 5.3 turns
corank one into analytic rank one, and the printed theorems turn that into a point. Here the point comes
from the Selmer group: with `Ш(E_ℓ/ℚ)` finite (`ZInQ.Bridge.finite_sha`, from
`OAI.NumberTheory.ShaFiniteness.main`), corank one is Mordell–Weil rank one
(`ZInQ.Bridge.rank_eq_one_of_selmerCorankOne`). So the proof below does not use Theorem 5.3 either, although
this package proves it (`ZInQ.Bridge.restrictedConverseGenuine`); the `example` after
`crm_of_casselsTateSquare` checks that the kernel's own route through Theorem 5.3 gives the same statement.

What is left is the input of Lemma 5.4, which the kernel states in three forms, each implying the next:
Cassels's theorem as printed (`SelmerTwoPower.CasselsIVThm11Elliptic`, the hypothesis `hCT`), the pairing in
the form of Poonen and Stoll at the curves `E_ℓ` (`PoleS12.CasselsTatePairingCurvesPS`), and the consequence
Lemma 5.4 uses (`PoleS12.CasselsTateSquareCurves`): for positive squarefree `ℓ ≡ 11 (mod 12)` and every
decomposition `Ш(E_ℓ/ℚ)[2^∞] ≅ (ℚ₂/ℤ₂)^t × F` with `F` finite, `#F[2]` is a square. OpenAI's library has
no Cassels–Tate pairing, so this file takes that input as a hypothesis.
-/

namespace ZInQ.Bridge

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower

/-- **A point of infinite order on each curve of Lemma 5.4.** For positive squarefree `ℓ ≡ 11 (mod 12)`
with `#SelM ℓ = 8`, the curve `E_ℓ` has a rational point of infinite order: Lemma 5.4 gives
`corank_{ℤ₂} Sel_{2^∞}(E_ℓ/ℚ) = 1`, and with `Ш(E_ℓ/ℚ)` finite that is rank one. -/
theorem exists_not_isOfFinAddOrder_of_casselsTateSquare (hCT : PoleS12.CasselsTateSquareCurves)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hsf : Squarefree ℓ) (h12 : ℓ % 12 = 11) (h8 : (PoleRC.SelM ℓ).ncard = 8) :
    ∃ P : (curve (ℓ : ℚ)).toAffine.Point, ¬ IsOfFinAddOrder P := by
  have := curve_isElliptic (ℓ := (ℓ : ℚ)) (by exact_mod_cast hℓ.ne')
  exact PoleRC.exists_not_isOfFinAddOrder_of_rank
    (rank_eq_one_of_selmerCorankOne _ (finite_sha _)
      (PoleS12.lemma54At_of_casselsTate hCT ℓ hℓ hsf h12 h8))

/-- **The kernel's hypothesis on the point** (`PoleRC.PoleRCPointHyp`), which offers analytic rank one as a
premise. The premise is not used. -/
theorem poleRCPointHyp_of_casselsTateSquare (hCT : PoleS12.CasselsTateSquareCurves) :
    PoleRC.PoleRCPointHyp := fun _ hℓ hsf h12 h8 _ =>
  exists_not_isOfFinAddOrder_of_casselsTateSquare hCT hℓ hsf h12 h8

/-- **`CR_M` from the Cassels–Tate square property of the curves `E_ℓ`**: if the explicit 2-Selmer system of
`E_ℓ` has dimension three and contains `(β, 1)`, then `(β, 1)` is the Kummer class of a rational point. The
kernel's complete 2-descent (`PoleRC.descentGlueM`) and Mordell's theorem at `E_ℓ` (`PoleRC.mordellWeilM`),
applied to the point of infinite order above. -/
theorem crm_of_casselsTateSquare (hCT : PoleS12.CasselsTateSquareCurves) : PoleRC.CRM :=
  fun ℓ hℓ hsf h12 h8 β hβ =>
    PoleRC.descentGlueM ℓ hℓ hsf h12 (PoleRC.mordellWeilM ℓ hℓ hsf h12)
      (exists_not_isOfFinAddOrder_of_casselsTateSquare hCT hℓ hsf h12 h8) h8 (β, 1) hβ

/-- The kernel's own route to `CR_M`, through Theorem 5.3 and analytic rank one
(`PoleRC.crm_of_restrictedConverse_proved_pt`), gives the same statement from what this package proves. -/
example (hCT : PoleS12.CasselsTateSquareCurves) : PoleRC.CRM :=
  PoleRC.crm_of_restrictedConverse_proved_pt SelmerCorankOne restrictedConverseGenuine
    (PoleS12.lemma54At_of_casselsTate hCT) (poleRCPointHyp_of_casselsTateSquare hCT)

/-- **Theorem 5.2 of the manuscript, from the Cassels–Tate square property of the curves `E_ℓ`**: `CR_M`
above and the kernel's simultaneous construction (`PoleRC.poleCompleteness_of_crm`,
`PoleS12.simultaneousConstruction`). -/
theorem poleCompleteness_of_casselsTateSquare (hCT : PoleS12.CasselsTateSquareCurves) :
    ZInQ.PoleCompleteness :=
  PoleRC.poleCompleteness_of_crm (crm_of_casselsTateSquare hCT) PoleS12.simultaneousConstruction

/-- **Theorem 5.2 of the manuscript, from Cassels's Theorem 1.1 of 1962** for every elliptic curve over
`ℚ`, the hypothesis `hCT` of `ZInQ.OneProof.frozenTarget`. -/
theorem poleCompleteness_of_casselsIV (hCT : CasselsIVThm11Elliptic) : ZInQ.PoleCompleteness :=
  poleCompleteness_of_casselsTateSquare
    (PoleS12.casselsTateSquareCurves_of_pairingPS (PoleS12.casselsTatePairingCurvesPS_of_casselsIV hCT))

end ZInQ.Bridge
