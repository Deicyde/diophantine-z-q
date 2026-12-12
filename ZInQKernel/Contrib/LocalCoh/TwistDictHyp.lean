import ZInQKernel.Contrib.RC53Assist.Calibration.GenuineLocalBlocks
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import ZInQKernel.Contrib.TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic

/-!
# The twist dictionary hypothesis at one place (lane C, interface with lane c-B's R2)

At a place `v ∈ S` the actual coefficient module `M_i = (E[2^i] ⊗ A_i)(α)`, restricted to the local
Galois group `G_{K_v}` along `locMap`, is the untwisted module `A_i ⊗_ℤ E^{(h)}[2^i]` of the local
quadratic twist `E^{(h)} = localTwist W h v` over `K_v`: the coefficient character `α` and the
quadratic twist cancel on `G_{K_v}` when `α` is locally the quadratic character of `√h`.

* `TwistDictHyp W i α v h` (structure, data): an `A_i`-linear isomorphism
  `e : M_i ≃ₗ[A_i] A_i ⊗_ℤ E^{(h)}(K_v^sep)[2^i]` (Tau Ceti's `TorsionCoeff`, the torsion over the
  separable closure, the coefficient module of the counted local duality prints), carrying the
  action of `locMap σ` on `M_i` to `id ⊗ σ` on the torsion, with `σ` read in Tau Ceti's absolute
  Galois group through `TauCeti.absoluteGaloisGroupRestrictEquiv`.

Lane c-B supplies it (`CalB.Local.twistDictHyp_of_locallyQuad`); lane C consumes it in the local
computations at the moving and active places.

Kind: definition (a hypothesis structure, data). No arithmetic input.
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)

/-- **The twist dictionary at `v`**: `M_i|_{G_{K_v}} ≅ A_i ⊗_ℤ E^{(h)}[2^i]` as `A_i[G_{K_v}]`-modules,
with `E^{(h)} = localTwist W h v` and its torsion over the separable closure of `K_v`. -/
structure TwistDictHyp {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
    (W : WeierstrassCurve K) (i : ℕ) (α : GKS K S →* (Acoef i)ˣ) (v : Places K S) (h : K) where
  /-- the `A_i`-linear identification of the coefficients -/
  e : Mcoef K S W i α ≃ₗ[Acoef i] (Acoef i ⊗[ℤ] (localTwist W h v.1).TorsionCoeff (2 ^ i))
  /-- it carries the action of `locMap σ` to `id ⊗ σ` -/
  he : ∀ (σ : Gloc K v.1) (x : Mcoef K S W i α),
    e (locMap K S v.1 σ • x) =
      ZInQ.Contrib.CloudB3RC53.Duality.baseChangeAct (Acoef i)
        ((localTwist W h v.1).TorsionCoeff (2 ^ i))
        (TauCeti.absoluteGaloisGroupRestrictEquiv (v.1.adicCompletion K) σ) (e x)

/-- At precision `0` the coefficient ring `A_0` is zero, so the twist dictionary holds trivially:
the structure is inhabited at every `K, S, W, α, v, h` (abstract non-vacuity witness; the witness
at the headline's data is lane c-B's producer). -/
def twistDictHyp_zero {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
    (W : WeierstrassCurve K) (α : GKS K S →* (Acoef 0)ˣ) (v : Places K S) (h : K) :
    TwistDictHyp W 0 α v h :=
  haveI : Subsingleton (ZMod (2 ^ 0)) := by
    rw [pow_zero]; exact inferInstanceAs (Subsingleton (ZMod 1))
  haveI : Subsingleton (Acoef 0) := inferInstance
  haveI : Subsingleton (Mcoef K S W 0 α) := Module.subsingleton (Acoef 0) _
  haveI : Subsingleton (Acoef 0 ⊗[ℤ] (localTwist W h v.1).TorsionCoeff (2 ^ 0)) :=
    Module.subsingleton (Acoef 0) _
  { e := LinearEquiv.ofSubsingleton _ _
    he := fun _ _ => Subsingleton.elim _ _ }

end ZInQ.Contrib.LocalCoh
