import ZInQKernel.Contrib.OneProof.Ms3StageInverse.OldCondPk
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.BcExt
import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.Assembly

/-!
# The old conditions at `P_K` on the fibre `t = 0` (D3, transfer along `fib0`)

At an old place above `2N`, the stage map of `2`-adic Kummer conditions into the stage conditions
(E4's `oldCondMap`), base-changed along `fib0 : A_s → ℤ/2^s`, is bijective in degrees `0` and `1`:
it is the base change of the bijective extension `A_s ⊗ U(T) ≃ U_s` (`OldCondPk`).

* `condMapTo_ofEq_bc_bijective`, `condMapTo_dite_bc_bijective` (PROVED, generic);
* `oldCondMap_bc_zero_bijective`, `oldCondMap_bc_one_bijective` (PROVED).

Kinds: PROVED. No inputs.
-/

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (ModTHom CondMapTo)

section Generic

variable {K : Type} [Field K] [NumberField K] {S' : Set (HeightOneSpectrum (𝓞 K))}
  {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (GKS K S') M] [SMulCommClass (GKS K S') k M] [TopologicalSpace M]
  [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul (GKS K S') M]
  {A : Type} [CommRing A] {σ : A →+* k} {t : k} {w : Places K S'}
  {B : Type} [CommRing B] [Algebra A B] [Algebra k B]
  (hσ : ∀ a : A, algebraMap k B (σ a) = algebraMap A B a) (ht : algebraMap k B t = 0)

/-- Bijectivity of a base-changed component survives transport along an equality of target
conditions. PROVED. -/
theorem condMapTo_ofEq_bc_bijective {X L : GCx A} {isrc : GHom X L}
    {φL : ModTHom σ t L (locAt K S' k M w)} {c c' : CondAt K S' k M w} (h : c = c')
    (m : CondMapTo σ t isrc φL c) (i : ℤ)
    (hb : Function.Bijective ((m.F.bc hσ ht).f i i rfl)) :
    Function.Bijective (((m.ofEq h).F.bc hσ ht).f i i rfl) := by
  subst h
  exact hb

/-- Bijectivity of a base-changed component of a map into a `dite` of conditions, on the true
branch. PROVED. -/
theorem condMapTo_dite_bc_bijective {X L : GCx A} {isrc : GHom X L}
    {φL : ModTHom σ t L (locAt K S' k M w)} {p : Prop} [hdec : Decidable p]
    {a : p → CondAt K S' k M w} {b : ¬p → CondAt K S' k M w}
    (ha : ∀ h, CondMapTo σ t isrc φL (a h)) (hb : ∀ h, CondMapTo σ t isrc φL (b h)) (hp : p)
    (i : ℤ) (hbij : Function.Bijective (((ha hp).F.bc hσ ht).f i i rfl)) :
    Function.Bijective (((CondMapTo.dite ha hb).F.bc hσ ht).f i i rfl) := by
  unfold CondMapTo.dite
  cases hdec with
  | isFalse hnp => exact absurd hp hnp
  | isTrue hp' => exact condMapTo_ofEq_bc_bijective hσ ht rfl (ha hp') i hbij

end Generic

/-! ### The stage map at `P_K` -/

section Stage

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerCondition tateKummerZ
  tateKummerZ_cocycle tateKummerCocycle)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (oldCondMap KummerPkInput fib0_algebraMap fib0_t)
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 Rz)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (hh : Fam.h x = 1) (hSs : S ⊆ P.S (n + 1)) (hkum : KummerPkInput P hFull n)

open scoped Classical in
/-- **D3 on the fibre, degree one**: at an old place above `2N`, the stage map of conditions,
base-changed along `fib0`, is bijective in degree one. PROVED. -/
theorem oldCondMap_bc_one_bijective (v₀ : Places C.K (P.S₀ (n + 1)))
    (hv : (v₀ : HeightOneSpectrum (𝓞 C.K)) ∈ P.Pk) :
    letI := (fib0 (n + 1)).toAlgebra
    Function.Bijective (((oldCondMap P hFull n hh hSs hkum v₀).F.bc (fib0_algebraMap (n + 1))
      (fib0_t (n + 1))).f 1 1 rfl) := by
  let _ : Algebra (StageRing (n + 1)) (Rz (n + 1)) := (fib0 (n + 1)).toAlgebra
  have _ := ZInQ.Manuscript.RC.KummerMaps.isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
    (ZInQ.Manuscript.RC.KummerMaps.ne_zero_of_sqrt (P.sh (n + 1)) (P.hs (n + 1)) (P.hs0 (n + 1)))
    (v₀ : HeightOneSpectrum (𝓞 C.K))
  unfold oldCondMap
  refine condMapTo_dite_bc_bijective _ _ _ _ hv 1 ?_
  exact bcSl_bijective_of_extendScalars (algebraMap ℤ_[2] (StageRing (n + 1)))
    (fib0_algebraMap (n + 1)) _ ((kummerPkMap P hFull (n + 1) hh hSs hv v₀.2).extend.f 1)
    (fun _ _ => rfl) (kummerPkMap_one_bijective P hFull (n + 1) hh hSs hv v₀.2)

open scoped Classical in
/-- **D3 on the fibre, degree zero**: at an old place above `2N`, the stage map of conditions,
base-changed along `fib0`, is bijective in degree zero. PROVED. -/
theorem oldCondMap_bc_zero_bijective (v₀ : Places C.K (P.S₀ (n + 1)))
    (hv : (v₀ : HeightOneSpectrum (𝓞 C.K)) ∈ P.Pk) :
    letI := (fib0 (n + 1)).toAlgebra
    Function.Bijective (((oldCondMap P hFull n hh hSs hkum v₀).F.bc (fib0_algebraMap (n + 1))
      (fib0_t (n + 1))).f 0 0 rfl) := by
  let _ : Algebra (StageRing (n + 1)) (Rz (n + 1)) := (fib0 (n + 1)).toAlgebra
  have _ := ZInQ.Manuscript.RC.KummerMaps.isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
    (ZInQ.Manuscript.RC.KummerMaps.ne_zero_of_sqrt (P.sh (n + 1)) (P.hs (n + 1)) (P.hs0 (n + 1)))
    (v₀ : HeightOneSpectrum (𝓞 C.K))
  unfold oldCondMap
  refine condMapTo_dite_bc_bijective _ _ _ _ hv 0 ?_
  exact bcSl_bijective_of_extendScalars (algebraMap ℤ_[2] (StageRing (n + 1)))
    (fib0_algebraMap (n + 1)) _ ((kummerPkMap P hFull (n + 1) hh hSs hv v₀.2).extend.f 0)
    (fun _ _ => rfl) (kummerPkMap_zero_bijective P hFull (n + 1) hh hSs hv v₀.2)

end Stage

end ZInQ.Contrib.OneProof.Ms3StageInverse
