import ZInQBridge.RestrictedConverse
import ZInQBridge.Height
import ZInQBridge.PoleCompleteness
import ZInQBridge.Headline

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
  `ℤ` is a Diophantine subset of `ℚ`, with the input of Lemma 5.4 as their one hypothesis.

All are compiled with Lean 4.34.1 against openai/math; the kernel, on Lean 4.35.0, does not import them. See
`bridge/README.md`.
-/
