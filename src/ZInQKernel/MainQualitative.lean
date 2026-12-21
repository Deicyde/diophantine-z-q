import ZInQKernel.MainGreenTao
import ZInQKernel.Qualitative.Headline

/-!
# The headline from H with an existential constant and PC

`ZInQ.headline_of_sixContactMinExists_poleCompleteness` proves the qualitative headline
`ZInQ.Headline` (`ℤ` is a Diophantine subset of `ℚ`, `ZInQKernel/Target.lean`) from two hypotheses:

* `SixContactMinExists` (`Hypotheses/HeightExists.lean`): for some `A`, `h(u) ≤ A · M_{S_mul}(u)²⁴` for
  every `u ∈ ℚ \ 𝒞`. This is hypothesis H (`SixContactMin`) with its constant `H₆(D)` quantified;
* `PoleCompleteness`, the manuscript's Theorem 5.2.

The main theorem `exists_bounded_integer_polynomial_defining_integers_of_sixContactMin_poleCompleteness`
(`ZInQKernel/MainGreenTao.lean`) proves the frozen target, with its number of variables and its bounds on
the degree and the coefficients, from `SixContactMin` and `PoleCompleteness`. The theorem here asks less of
the height estimate and concludes less: its polynomial depends on the constant `A`, and it has no bounds.
The proof is in `ZInQKernel/Qualitative/`: the multiplication guard and the precision shift are chosen
after `A` (`Qualitative.multiplication_exact`, `Qualitative.main_iff`).

As in the main theorem, the slope representation comes from route AP, with Szemerédi's theorem in the
primes (`ZInQ.greenTaoDense`) and Proposition D (`ZInQ.Density.goodPrimeDensity`) proved in Lean.

## Trust

No `axiom` is involved: the trust boundary is the hypothesis list of each theorem. Neither hypothesis
is proved in this package. A logarithmic bound `LogContactMin` implies `SixContactMinExists`
(`sixContactMinExists_of_logContactMin`).
-/

namespace ZInQ

/-- **The slope representation of route AP**, with no hypothesis: from Szemerédi's theorem in the primes
(`greenTaoDense`) and Proposition D (`Density.goodPrimeDensity`). -/
theorem Mult.slopeRepresentationAP : Mult.SlopeRepresentationAP :=
  Mult.slopeRepresentationAP_of_goodPrimeAP
    (goodPrimeAP_of_greenTaoDense greenTaoDense Density.goodPrimeDensity)

/-- **The headline from H with an existential constant and PC.** If for some `A` every `u ∈ ℚ \ 𝒞` has
`h(u) ≤ A · M_{S_mul}(u)²⁴` (`SixContactMinExists`), and pole completeness holds (`PoleCompleteness`, the
manuscript's Theorem 5.2), then `ℤ` is a Diophantine subset of `ℚ`: the integers are exactly the first
coordinates of the rational zeros of one polynomial with integer coefficients. The polynomial depends on
`A`; its number of variables, degree and coefficients are not bounded here. -/
theorem headline_of_sixContactMinExists_poleCompleteness
    (hH : SixContactMinExists) (hPC : PoleCompleteness) : Headline :=
  Qualitative.headline_of_sixContactMinExists hH hPC Mult.slopeRepresentationAP

/-- **The headline from the logarithmic height bound and PC.** If for some `C` every `u ∈ ℚ \ 𝒞` has
`h(u) ≤ C · (1 + log M_{S_mul}(u))` (`LogContactMin`), and pole completeness holds, then `ℤ` is a
Diophantine subset of `ℚ`. -/
theorem headline_of_logContactMin_poleCompleteness
    (hL : LogContactMin) (hPC : PoleCompleteness) : Headline :=
  headline_of_sixContactMinExists_poleCompleteness (sixContactMinExists_of_logContactMin hL) hPC

end ZInQ
