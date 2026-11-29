import Mathlib
import ZInQKernel.Contrib.OneProof.SelmerTwoPower
import ZInQKernel.Contrib.OneProof.CasselsIV.InfDivisible

/-!
# The Cassels–Tate pairing with kernel the infinitely divisible part (the row)

* `SelmerTwoPower.CasselsTatePairingInfDiv E`: there is a biadditive alternating pairing
  `Ш(E/ℚ) × Ш(E/ℚ) → ℚ/ℤ` whose left kernel is `χ`, the group of infinitely divisible elements of
  `Ш(E/ℚ)` (`CasselsIV.infDivisible`);
* `PoleS12.CasselsTatePairingInfDivCurves`: that statement for the curves `E_ℓ`, with the binder of
  `PoleS12.CasselsTatePairingCurves`.

This is the form printed in Cassels, *Arithmetic on curves of genus 1. IV. Proof of the
Hauptvermutung*, J. reine angew. Math. 211 (1962), 95–112, Theorem 1.1, p. 95, and §3 (viii),
p. 104. It replaces the divisible-part form of `SelmerTwoPower.CasselsTatePairing` (kernel the
maximal divisible subgroup) by the paper's own infinitely-divisible form. It makes no finiteness
assumption on `Ш(E/ℚ)` or on its quotient by `χ`.
-/

namespace ZInQ.Manuscript.SelmerTwoPower

/-- **The Cassels–Tate pairing for an elliptic curve `E/ℚ`, kernel = `χ`** (existence form): an
alternating biadditive pairing `Ш(E/ℚ) × Ш(E/ℚ) → ℚ/ℤ` whose left kernel is the group `χ` of
infinitely divisible elements of `Ш(E/ℚ)`, the elements divisible in `Ш(E/ℚ)` by every nonzero
natural number (Cassels, J. reine angew. Math. 211 (1962), Theorem 1.1, p. 95, and §3 (viii),
p. 104). It replaces the divisible-part form of `CasselsTatePairing` by the paper's own
infinitely-divisible form, with no finiteness assumption. The codomain is written out as
`ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)`, exactly the body of `SelmerTwoPower.QZ`, so the two agree
by `rfl`; this file does not import the file that defines `QZ`. -/
def CasselsTatePairingInfDiv (E : WeierstrassCurve ℚ) : Prop :=
  ∃ b : sha E →+ sha E →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ), (∀ x, b x x = 0) ∧
    ∀ x, (∀ y, b x y = 0) ↔ x ∈ ZInQ.CasselsIV.infDivisible (sha E)

end ZInQ.Manuscript.SelmerTwoPower

namespace ZInQ.Manuscript.PoleS12

/-- **The Cassels–Tate pairing for the curves `E_ℓ`, kernel = `χ`**
(`SelmerTwoPower.CasselsTatePairingInfDiv` at `E_ℓ : y² = x(x − ℓ)(x + 3ℓ)` for positive squarefree
`ℓ ≡ 11 (mod 12)`, the curves of Theorem 5.3 and Lemma 5.4; Cassels, J. reine angew. Math. 211
(1962), Theorem 1.1, p. 95, and §3 (viii), p. 104). -/
def CasselsTatePairingInfDivCurves : Prop :=
  ∀ ℓ : ℕ, 0 < ℓ → Squarefree ℓ → ℓ % 12 = 11 →
    SelmerTwoPower.CasselsTatePairingInfDiv (ZInQ.Manuscript.curve ℓ)

end ZInQ.Manuscript.PoleS12
