import ZInQBridge.RestrictedConverse
import ZInQBridge.Height

/-!
# The bridge to openai/math

Two statements of the kernel, proved from Lean proofs that OpenAI published in openai/math:

* `ZInQ.Bridge.restrictedConverseGenuine` proves Theorem 5.3 of the manuscript
  (`ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine`, the hypothesis `hRC` of `ZInQ.OneProof.frozenTarget`)
  from the finiteness of the Tate–Shafarevich group and the rank form of the Birch–Swinnerton-Dyer conjecture;
* `ZInQ.Bridge.logContactMin` and `ZInQ.Bridge.sixContactMinExists` prove the height bound with an existential
  constant (`ZInQ.LogContactMin`, `ZInQ.SixContactMinExists`) from the abc conjecture.

Both are compiled with Lean 4.34.1 against openai/math; the kernel, on Lean 4.35.0, does not import them. See
`bridge/README.md`.
-/
