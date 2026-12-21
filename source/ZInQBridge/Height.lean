import ZInQBridge.ClassicalABC
import ZInQKernel.Contrib.OneProof.BhargavaBurungale.HeightFromABC
import ZInQKernel.Hypotheses.HeightExists

/-!
# The height bound with an existential constant, from OpenAI's abc theorem

The kernel states two height bounds with a quantified constant (`ZInQKernel/Hypotheses/HeightExists.lean`):
`ZInQ.LogContactMin`, `h(u) ≤ C · (1 + log M_{S_mul}(u))` for some `C` and every `u ∈ ℚ \ 𝒞`, and
`ZInQ.SixContactMinExists`, `h(u) ≤ A · M_{S_mul}(u)²⁴` for some `A`. This file proves both.

The arithmetic is the kernel's own: `ZInQ.BhargavaBurungale.rationalLogHeightInput_of_classicalABC`
(`ZInQKernel/Contrib/OneProof/BhargavaBurungale/HeightFromABC.lean`) derives `h(u) ≤ B + log M_S(u)` for every finite
set `S` of primes from classical abc, through the six-contact identity
`Δ³ = 243 f² + 100 k²`. `ZInQ.Bridge.classicalABC` supplies classical abc from OpenAI's theorem, and `S_mul` is a set
of primes.

Neither statement is `ZInQ.SixContactMin`, the hypothesis H of the kernel's main theorems: that one has the fixed
constant `H₆(D)`, and nothing here bounds the constant that abc gives.
-/

namespace ZInQ.Bridge

/-- Every element of `S_mul` is prime. The kernel proves this as `Mult.prime_of_mem_S_mul`, in
`Multiplication/Certificate/ConstantsProperties.lean`, a module the bridge does not import. This proof has the same
three cases, and takes the catalogue case from `Mult.mem_catalogue` and `cataloguePrime_spec`. -/
theorem prime_of_mem_S_mul {p : ℕ} (hp : p ∈ ZInQ.Mult.S_mul) : p.Prime := by
  rcases ZInQ.Mult.mem_S_mul.1 hp with h | h | h
  · exact (ZInQ.Mult.mem_S_ht.1 h).1
  · obtain ⟨r, i, hr, hcop, -, h⟩ := ZInQ.Mult.mem_catalogue.1 h
    rw [h]
    exact (ZInQ.cataloguePrime_spec hr hcop i).1
  · exact h.1

/-- **The logarithmic height bound** `ZInQ.LogContactMin`: for some `C` and every `u ∈ ℚ \ 𝒞`,
`h(u) ≤ C · (1 + log M_{S_mul}(u))`. The kernel's derivation gives `h(u) ≤ B + log M_{S_mul}(u)`; since
`M_{S_mul}(u) ≥ 1`, `C = max(B, 1)` works. -/
theorem logContactMin : ZInQ.LogContactMin := by
  obtain ⟨B, hB⟩ := ZInQ.BhargavaBurungale.rationalLogHeightInput_of_classicalABC classicalABC
    ZInQ.Mult.S_mul (fun _ hp => prime_of_mem_S_mul hp)
  refine ⟨max B 1, fun u hu => ?_⟩
  have hM : (1 : ℝ) ≤ (ZInQ.contactSupport ZInQ.Mult.S_mul u : ℝ) :=
    Nat.one_le_cast.2 (ZInQ.contactSupport_pos ZInQ.Mult.S_mul u)
  have hlog : 0 ≤ Real.log (ZInQ.contactSupport ZInQ.Mult.S_mul u : ℝ) := Real.log_nonneg hM
  have h1 : B ≤ max B 1 := le_max_left B 1
  have h2 : (1 : ℝ) ≤ max B 1 := le_max_right B 1
  calc ZInQ.ratHeight u ≤ B + Real.log (ZInQ.contactSupport ZInQ.Mult.S_mul u : ℝ) := hB u hu
    _ ≤ max B 1 * (1 + Real.log (ZInQ.contactSupport ZInQ.Mult.S_mul u : ℝ)) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h2) hlog]

/-- **Hypothesis H with an existential constant**, `ZInQ.SixContactMinExists`: for some `A` and every `u ∈ ℚ \ 𝒞`,
`h(u) ≤ A · M_{S_mul}(u)²⁴`. From the logarithmic bound, by the kernel's `sixContactMinExists_of_logContactMin`. -/
theorem sixContactMinExists : ZInQ.SixContactMinExists :=
  ZInQ.sixContactMinExists_of_logContactMin logContactMin

end ZInQ.Bridge
