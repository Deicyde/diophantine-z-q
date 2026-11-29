import Mathlib
import ZInQKernel.Contrib.OneProof.SelmerTwoPower

/-!
# Cassels IV, Theorem 1.1, as printed (the row)

* `SelmerTwoPower.CasselsIVThm11 E`: Theorem 1.1 of Cassels, *Arithmetic on curves of genus 1.
  IV. Proof of the Hauptvermutung*, J. reine angew. Math. 211 (1962), 95–112, p. 95, for an
  elliptic curve `E` over `ℚ`, in the printed form: a skew-symmetric (alternating) biadditive
  pairing on `Ш(E/ℚ)` with values in `ℚ/ℤ` satisfying the `m`-criterion;
* `PoleS12.CasselsIVThm11Curves`: that statement for the curves `E_ℓ`, with the binder of
  `PoleS12.CasselsTatePairingCurves`.
-/

namespace ZInQ.Manuscript.SelmerTwoPower

/-- **Cassels IV, Theorem 1.1, as printed.** The enunciation (Cassels, J. reine angew. Math. 211
(1962), p. 95, italic in print; footnote markers omitted):

"Theorem 1. 1. Let k be an algebraic numberfield, C an abelian variety of dimension 1 and Ш the
corresponding Tate-Šafarevič group of classes of principal homogeneous spaces for C defined over
k which are everywhere locally trivial. Then there exists a naturally-defined skew-symmetric form
l(ξ, η) defined for ξ, η ∈ Ш and taking values in the group Q/Z of the rationals modulo 1 which
has the following property:

Let m be a natural number and suppose that l(ξ, η) = 0 for all ξ ∈ Ш such that mξ = 0; then
η = mH for some H ∈ Ш."

Reading steps:
* (i) "skew-symmetric" is `∀ ξ, l ξ ξ = 0`, by the paper's own definition in stage (viii), p. 104:
  "l(ξ, η) is skewsymmetric, i. e. l(ξ, ξ) = 0 for all ξ";
* (ii) "form … defined for ξ, η ∈ Ш" is a biadditive map `sha E →+ sha E →+ _`, as in §3, p. 101:
  "l(ξ, η) is bilinear in ξ, η";
* (iii) "natural number" is `0 < m`; the printed `η = mH` is written `m • H = η`;
* (iv) "naturally-defined" is dropped, which makes the statement weaker than the print;
* (v) `k = ℚ`, and `C` is the given elliptic curve `E`;
* (vi) `Ш` is `sha E`, the classes of `H¹(G_ℚ, E(ℚˢ))` that are everywhere locally trivial; the
  paper identifies classes of homogeneous spaces with continuous `H¹` on p. 98 and in its
  footnote 12;
* (vii) the codomain is written out as `ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)`, exactly the body of
  `SelmerTwoPower.QZ`, so the two agree by `rfl`; this file does not import the file that
  defines `QZ`;
* (viii) the group law on `C` is the divisor law of p. 97 with zero the distinguished point `𝔬`,
  i.e. the chord-and-tangent law on `E.Point`; `k̄` is the separable closure `ℚˢ` (char. 0).

The roman gloss after the theorem ("In other words, l sets Ш / Ч in complete duality with itself,
where Ч is the group of infinitely divisible elements of Ш") is not part of the enunciation and
is not stated here. Neither is the finiteness of the `q`-primary part `Ц(q)` of `Ц = Ш / Ч` from
the proof of Theorem 1.1 on p. 105; the consumer `casselsTateSquare_of_casselsIVThm11` needs
neither.

The row asserts only that such a form exists. It does not identify `l` with Cassels's constructed
pairing or assert its naturality, and the consumers use only the stated properties.

The definition is stated for any Weierstrass curve over `ℚ`. It is applied only to the curves
`E_ℓ` (`CasselsIVThm11Curves`), which are elliptic because their discriminant is `2304 ℓ⁶ ≠ 0`
for `ℓ > 0`. -/
def CasselsIVThm11 (E : WeierstrassCurve ℚ) : Prop :=
  ∃ l : sha E →+ sha E →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ), (∀ ξ, l ξ ξ = 0) ∧
    ∀ m : ℕ, 0 < m → ∀ η : sha E, (∀ ξ : sha E, m • ξ = 0 → l ξ η = 0) →
      ∃ H : sha E, m • H = η

end ZInQ.Manuscript.SelmerTwoPower

namespace ZInQ.Manuscript.PoleS12

/-- **Cassels IV, Theorem 1.1, as printed, for the curves `E_ℓ`**
(`SelmerTwoPower.CasselsIVThm11` at `E_ℓ : y² = x(x − ℓ)(x + 3ℓ)` for positive squarefree
`ℓ ≡ 11 (mod 12)`, the curves of Theorem 5.3 and Lemma 5.4; Cassels, J. reine angew. Math. 211
(1962), Theorem 1.1, p. 95). -/
def CasselsIVThm11Curves : Prop :=
  ∀ ℓ : ℕ, 0 < ℓ → Squarefree ℓ → ℓ % 12 = 11 →
    SelmerTwoPower.CasselsIVThm11 (ZInQ.Manuscript.curve ℓ)

end ZInQ.Manuscript.PoleS12
