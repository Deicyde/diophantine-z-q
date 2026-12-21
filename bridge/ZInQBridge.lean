import ZInQBridge.RestrictedConverse
import ZInQBridge.Height
import ZInQBridge.PoleCompleteness
import ZInQBridge.Headline
import ZInQBridge.RootNumber
import ZInQBridge.RootNumber.Sign

/-!
# The bridge to openai/math

* `ZInQ.Bridge.rootNumberNegOneCurves` proves the sign is −1 for every positive squarefree
  `ℓ ≡ 11 (mod 12)`. The twists at 959 and 1139 determine the sign without computing the full conductor.
* `ZInQ.Bridge.headline : ZInQ.Headline` applies `headline_of_rootNumber` to this result, proving that
  ℤ is Diophantine in ℚ with no hypotheses.

The intermediate and conditional results are listed below.


* `ZInQ.Bridge.restrictedConverseGenuine` proves Theorem 5.3 of the manuscript
  (`ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine`, the hypothesis `hRC` of `ZInQ.OneProof.frozenTarget`)
  from the finiteness of the Tate–Shafarevich group and the rank form of the Birch–Swinnerton-Dyer conjecture;
* `ZInQ.Bridge.logContactMin` and `ZInQ.Bridge.sixContactMinExists` prove the height bound with an existential
  constant (`ZInQ.LogContactMin`, `ZInQ.SixContactMinExists`) from the abc conjecture;
* `ZInQ.Bridge.poleCompleteness_of_casselsTateSquare` proves pole completeness (`ZInQ.PoleCompleteness`, the
  manuscript's Theorem 5.2) from the input of Lemma 5.4, with the first item for Theorem 5.3 and the rank of
  `E_ℓ(ℚ)` for the point of infinite order;
* `ZInQ.Bridge.headline_of_casselsTateSquare` and `ZInQ.Bridge.headline_of_casselsIV` prove `ZInQ.Headline`, that
  `ℤ` is a Diophantine subset of `ℚ`, with the input of Lemma 5.4 as their one hypothesis;
* `ZInQ.Bridge.headline_of_vanishing` proves `ZInQ.Headline` from a weaker hypothesis, that `L(E_ℓ, s)` vanishes at
  `s = 1` at the curves of Lemma 5.4, and `ZInQ.Bridge.headline_of_rootNumber` from the statement that the functional
  equation of `L(E_ℓ, s)` has sign `−1`; the point of infinite order comes from OpenAI's theorem on the rank.

All are compiled with Lean 4.34.1 against openai/math; the kernel, on Lean 4.35.0, does not import them. See
`bridge/README.md`.
-/
