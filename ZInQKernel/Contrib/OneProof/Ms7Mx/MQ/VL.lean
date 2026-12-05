import ZInQKernel.Contrib.OneProof.Ms7Mx.R16.BaseDL

/-!
# The valuation of the fixed multiplier

Manuscript `diophantine_zq.tex`: the fixed multiplier `L = m₀ C_π C_bad 2^{2e}` of the classes
(tex 3071–3075, with `e = n + 2`, tex 2882–2887), whose `2`-adic valuation enters as a term
(tex 4061–4064).

* `vLOf D` (definition): the `2`-adic valuation of the multiplier `D.L` of the base datum
  `RetainedInstanceDataL`, as an integer: the value of `vL` in the eq35 inputs and in the post
  leaves (one `L` for both);
* `vLOf_eq` (PROVED, `rfl`), `vLOf_nonneg` (PROVED), `two_pow_vLOf_dvd` (PROVED: `2 ^ v₂(L) ∣ L`).

Change record (a fidelity narrowing, not a soundness one: downstream reads `vL` only through
`C₀ = 2 vL + 2 G₀ + 5`): the fields `vL : ℤ`, `hvL : 0 ≤ vL` of the eq35 inputs and of the post
leaves become `vLOf D` and `vLOf_nonneg D` for the multiplier `D.L` of the base datum; the tie of
the classes to `L` (the classes are `L` times the `θ`-weighted Kummer classes) waits for the re-pin
of the classes.

Kinds: definition and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.MQ

open ZInQ.Manuscript.RC.Uniform (Lambda)

variable {S : Type} [CommRing S] [Algebra Lambda S] {O : Subring S} {ℓ : ℕ}
  [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
  {r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W}

/-- **The valuation of the fixed multiplier** (tex 3071–3075, 4061–4064): `v₂(L)` for the
multiplier `L` of the base datum, as an integer. Kind: definition. -/
def vLOf (D : ZInQKernel.OneProof.R16.BaseDL.RetainedInstanceDataL S O W r) : ℤ :=
  (padicValNat 2 D.L : ℤ)

/-- The value of `vLOf` (PROVED, `rfl`). -/
theorem vLOf_eq (D : ZInQKernel.OneProof.R16.BaseDL.RetainedInstanceDataL S O W r) :
    vLOf D = (padicValNat 2 D.L : ℤ) :=
  rfl

/-- **The valuation is nonnegative** (PROVED). -/
theorem vLOf_nonneg (D : ZInQKernel.OneProof.R16.BaseDL.RetainedInstanceDataL S O W r) :
    0 ≤ vLOf D :=
  Int.natCast_nonneg _

/-- **`2 ^ v₂(L)` divides `L`** (PROVED). -/
theorem two_pow_vLOf_dvd (D : ZInQKernel.OneProof.R16.BaseDL.RetainedInstanceDataL S O W r) :
    2 ^ padicValNat 2 D.L ∣ D.L :=
  pow_padicValNat_dvd

end ZInQ.Contrib.OneProof.Ms7Mx.MQ
