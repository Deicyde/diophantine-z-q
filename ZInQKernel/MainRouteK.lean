import ZInQKernel.MainGreenTao
import ZInQKernel.Hypotheses.CertifiedRank
import ZInQKernel.RouteK.Assembly.PoleCompleteness
import ZInQKernel.RouteK.Selmer.Prop0

/-!
# The main theorem on Route K: CR₃ in place of pole completeness

The main theorems of `ZInQKernel/Main.lean` and `ZInQKernel/MainGreenTao.lean` take pole
completeness PC for the pole curve in force (`ZInQ.PoleCurve`). This file states them for the
congruent number curves `y² = x(x - ℓ)(x + ℓ)`, where PC is a theorem from the certified-rank
hypothesis CR₃ (`CertifiedRank`, `poleCompleteness_of_certifiedRank`): the descent lemma DL
(`RouteK.descent_lemma`) produces, for every admissible input, two congruent number curves whose
explicit 2-Selmer systems have dimension 3 and contain the class `β`; CR₃ turns these certificates
into rational points, and the points give a zero of the pole polynomial.

CR₃^Sel (`RouteK.Selmer.CertifiedRankSel`) is CR₃ stated with the 2-Selmer group `Sel₂(C_d)`
itself; Proposition 0 (`RouteK.Selmer.certifiedRank_of_certifiedRankSel`) turns it into CR₃. The
variants in `ZInQKernel/RouteK/` and `ZInQKernel/MainLiterature.lean` reduce CR₃^Sel further.

The target `FrozenTarget` is the one the manuscript's route proves
(`exists_bounded_integer_polynomial_defining_integers_of_sixContactMin_poleCompleteness` with PC
for the curves `y² = x(x - ℓ)(x + 3ℓ)`); the witnessing polynomial differs in the pole template.
-/

namespace ZInQ

-- Route K: the pole polynomial of the congruent number curves `y² = x(x - ℓ)(x + ℓ)`.
attribute [local instance] ZInQ.PoleCurve.congruent

/-- **Main theorem, with CR₃^Sel and 22P.** Under hypotheses H (`SixContactMin`), CR₃^Sel
(`RouteK.Selmer.CertifiedRankSel`) and 22P, there is an integer polynomial in `292890231905`
variables, of degree below `2↑↑7` and with coefficients below `2↑↑8`, whose rational zero projection
to the first variable is exactly `ℤ`.

CR₃^Sel says: for squarefree `d ≡ 5 (mod 8)`, if `dim_{𝔽₂} Sel₂(C_d) = 3` and some Selmer class
`(a, b)` has `|a| ≡ 7 (mod 8)`, then every Selmer class comes from a rational point. -/
theorem exists_bounded_integer_polynomial_defining_integers_of_certifiedRankSel
    (hH : SixContactMin) (hCRS : RouteK.Selmer.CertifiedRankSel)
    (h22 : FixedPrimePattern) : FrozenTarget :=
  exists_bounded_integer_polynomial_defining_integers_of_poleCompleteness hH
    (poleCompleteness_of_certifiedRank (RouteK.Selmer.certifiedRank_of_certifiedRankSel hCRS)) h22

/-- **Theorem 1.1** from 6C_min and CR₃ alone. The twenty-two-prime pattern 22P is replaced by
route AP, whose hypothesis follows from Szemerédi's theorem in the primes (`ZInQ.greenTaoDense`) and
Proposition D (`ZInQ.Density.goodPrimeDensity`), both proved in Lean. -/
theorem exists_bounded_integer_polynomial_defining_integers_of_sixContactMin_certifiedRank
    (hH : SixContactMin) (hCR : CertifiedRank) : FrozenTarget :=
  exists_bounded_integer_polynomial_defining_integers_of_sixContactMin_poleCompleteness hH
    (poleCompleteness_of_certifiedRank hCR)

/-- **Theorem 1.1** from 6C_min and CR₃^Sel (`RouteK.Selmer.CertifiedRankSel`) alone; see
`exists_bounded_integer_polynomial_defining_integers_of_sixContactMin_certifiedRank`. -/
theorem exists_bounded_integer_polynomial_defining_integers_of_sixContactMin_certifiedRankSel
    (hH : SixContactMin) (hCRS : RouteK.Selmer.CertifiedRankSel) : FrozenTarget :=
  exists_bounded_integer_polynomial_defining_integers_of_sixContactMin_certifiedRank hH
    (RouteK.Selmer.certifiedRank_of_certifiedRankSel hCRS)

end ZInQ
