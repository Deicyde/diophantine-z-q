import ZInQBridge.Height
import ZInQBridge.PoleCompleteness
import ZInQKernel.MainQualitative

/-!
# The headline, with one input left

`ZInQ.Headline` says that `ℤ` is a Diophantine subset of `ℚ`. The kernel proves it from a six-contact
height estimate with any constant and pole completeness
(`ZInQ.headline_of_sixContactMinExists_poleCompleteness`, `ZInQKernel/MainQualitative.lean`). Both are
supplied here, in one Lean environment:

* the height estimate is `ZInQ.Bridge.sixContactMinExists`, from OpenAI's proof of the abc conjecture;
* pole completeness is `ZInQ.Bridge.poleCompleteness_of_casselsTateSquare`, from OpenAI's proof that
  Tate–Shafarevich groups are finite, and from the input of Lemma 5.4.

So neither the height estimate nor Theorem 5.3 is a hypothesis of the theorems below, and Theorem 5.3 is not
used in their proofs. Their one hypothesis is the input of Lemma 5.4, in the weakest form the kernel states
(`PoleS12.CasselsTateSquareCurves`) and as Cassels's Theorem 1.1 of 1962
(`SelmerTwoPower.CasselsIVThm11Elliptic`, the hypothesis `hCT` of `ZInQ.OneProof.frozenTarget`).

This is the qualitative headline, not the frozen target: the polynomial depends on the constant of the abc
conjecture, and nothing bounds its number of variables, its degree or its coefficients.
-/

namespace ZInQ.Bridge

open ZInQ.Manuscript

/-- **`ℤ` is a Diophantine subset of `ℚ`, given the Cassels–Tate square property of the curves `E_ℓ`**:
for positive squarefree `ℓ ≡ 11 (mod 12)` and every decomposition `Ш(E_ℓ/ℚ)[2^∞] ≅ (ℚ₂/ℤ₂)^t × F` with `F`
finite, `#F[2]` is a square. -/
theorem headline_of_casselsTateSquare (hCT : PoleS12.CasselsTateSquareCurves) : ZInQ.Headline :=
  ZInQ.headline_of_sixContactMinExists_poleCompleteness sixContactMinExists
    (poleCompleteness_of_casselsTateSquare hCT)

/-- **`ℤ` is a Diophantine subset of `ℚ`, given Cassels's Theorem 1.1 of 1962** for every elliptic curve
over `ℚ`: a bilinear form `l` on `Ш(E/ℚ)` with `l(ξ, ξ) = 0`, such that `η` is divisible by `m` in `Ш` when
`l(ξ, η) = 0` for every `ξ` with `mξ = 0`. -/
theorem headline_of_casselsIV (hCT : SelmerTwoPower.CasselsIVThm11Elliptic) : ZInQ.Headline :=
  ZInQ.headline_of_sixContactMinExists_poleCompleteness sixContactMinExists
    (poleCompleteness_of_casselsIV hCT)

end ZInQ.Bridge
