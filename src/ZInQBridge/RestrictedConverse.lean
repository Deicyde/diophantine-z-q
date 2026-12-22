import ZInQBridge.RestrictedConverseOfSha
import ZInQBridge.ShaCompare

/-!
# Theorem 5.3 of the manuscript (restricted converse, `hyp:RC`)

`ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine`, the hypothesis `hRC` of
`ZInQ.OneProof.frozenTarget`, proved from OpenAI's formalisation (openai/math, `lean/`):
finiteness of the Tate–Shafarevich group (`OAI.NumberTheory.ShaFiniteness.main`) and the rank form of
Birch–Swinnerton-Dyer (`OAI.NumberTheory.BSD.RADCOM.main`), with Tau Ceti's Mordell–Weil theorem.
-/

namespace ZInQ.Bridge

/-- **Theorem 5.3 of the manuscript.** For every positive squarefree `ℓ ≡ 11 (mod 12)`,
`corank_{ℤ₂} Sel_{2^∞}(E_ℓ/ℚ) = 1` implies `ord_{s=1} L(E_ℓ, s) = 1`. -/
theorem restrictedConverseGenuine : ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_finite_sha fun ℓ hpos => by
    have := curve_isElliptic (ℓ := (ℓ : ℚ)) (by exact_mod_cast hpos.ne')
    exact finite_sha _

end ZInQ.Bridge
