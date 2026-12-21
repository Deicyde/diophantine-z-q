import ZInQBridge.ShaCompare.Local
import OAI.NumberTheory.ShaFiniteness

/-!
# Finiteness of the Tate–Shafarevich group of the manuscript, from openai/math

`OAI.NumberTheory.ShaFiniteness.main` (openai/math, `lean/OAI/NumberTheory/ShaFiniteness.lean`) proves
that `OAI.NumberTheory.ShaFiniteness.Sha E` is finite for every elliptic curve `E` over `ℚ`. That
group is cut out of `H¹(Gal(Qbar/ℚ), E(Qbar))` (locally constant crossed homomorphisms modulo
principal ones, `Qbar` an algebraic closure of `ℚ`) by the restriction maps to `ℝ` and to every
`ℚ_p`. The project's `ZInQ.Manuscript.SelmerTwoPower.sha E` is cut out of Tau Ceti's continuous
cohomology `H¹(G_ℚ, E(ℚˢ))` (separable closure, discrete coefficients) by Tau Ceti's restriction
maps at the same places.

This file builds an injective homomorphism `shaCompare E : sha E →+ Sha E` and deduces
`ZInQ.Bridge.finite_sha`. The construction is in `ZInQBridge/ShaCompare/Global.lean` (the map on
`H¹` induced by an isomorphism `ℚˢ ≃ Qbar`, and its injectivity) and
`ZInQBridge/ShaCompare/Local.lean` (the local conditions correspond; this uses that Tau Ceti's
restriction maps do not depend on the embedding of separable closures, reproved there directly).
-/

noncomputable section

namespace ZInQ.Bridge

open TauCeti TauCeti.ContCohomology WeierstrassCurve
open OAI.NumberTheory.ShaFiniteness ZInQ.Manuscript.SelmerTwoPower
open scoped Classical

/-- The comparison map sends the project's `sha E` into OpenAI's `Sha E`. -/
theorem ShaCompare.Φ0_mem_Sha (E : WeierstrassCurve ℚ)
    (c : H1 (AbsoluteGaloisGroup ℚ) E.PointCoeff) (hc : c ∈ sha E) :
    ShaCompare.Φ0 E c ∈ Sha E := by
  induction c using QuotientAddGroup.induction_on with
  | _ z =>
    rw [sha, AddSubgroup.mem_inf, mem_shafarevichTateGroup_iff,
      mem_shafarevichTateGroup_iff] at hc
    rw [Sha, AddMonoidHom.mem_ker]
    refine Prod.ext ?_ (funext fun p => ?_)
    · exact ShaCompare.res_Φ0_eq_zero E ℝ _ z (hc.2 ())
    · exact ShaCompare.res_Φ0_eq_zero E (Padic p.val) _ z (hc.1 p)

/-- **The comparison of the two Tate–Shafarevich groups**: an injective homomorphism from the
project's `sha E` (Tau Ceti) to `OAI.NumberTheory.ShaFiniteness.Sha E` (openai/math). -/
def shaCompare (E : WeierstrassCurve ℚ) : sha E →+ Sha E :=
  ((ShaCompare.Φ0 E).comp (sha E).subtype).codRestrict (Sha E)
    fun c => ShaCompare.Φ0_mem_Sha E c c.2

theorem shaCompare_injective (E : WeierstrassCurve ℚ) : Function.Injective (shaCompare E) :=
  fun _ _ h => Subtype.ext (ShaCompare.Φ0_injective E (congrArg Subtype.val h))

/-- **`Sha(E/ℚ)` is finite**, for the project's definition, by OpenAI's theorem. -/
theorem finite_sha (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Finite (ZInQ.Manuscript.SelmerTwoPower.sha E) :=
  haveI : Finite (Sha E) := OAI.NumberTheory.ShaFiniteness.main E inferInstance
  Finite.of_injective _ (shaCompare_injective E)

end ZInQ.Bridge
