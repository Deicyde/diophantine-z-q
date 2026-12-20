import ZInQBridge.RestrictedConverse

/-!
# The bridge to openai/math

`ZInQ.Bridge.restrictedConverseGenuine` proves Theorem 5.3 of the manuscript
(`ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine`, the hypothesis `hRC` of `ZInQ.OneProof.frozenTarget`)
from OpenAI's Lean proofs of the finiteness of the Tate–Shafarevich group and of the rank form of the
Birch–Swinnerton-Dyer conjecture. It is compiled with Lean 4.34.1 against openai/math; the kernel, on Lean 4.35.0,
does not import it. See `bridge/README.md`.
-/
