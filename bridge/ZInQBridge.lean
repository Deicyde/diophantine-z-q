import ZInQBridge.RestrictedConverse
import ZInQBridge.Height
import ZInQBridge.PoleCompleteness
import ZInQBridge.Headline
import ZInQBridge.RootNumber

/-!
# The bridge to openai/math

Statements of the kernel, proved in one Lean environment with Lean proofs that OpenAI published in openai/math:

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
