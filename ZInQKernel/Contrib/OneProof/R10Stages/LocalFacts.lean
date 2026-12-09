import ZInQKernel.Contrib.OneProof.R10Stages.Fibre
import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreLocalStage

/-!
# The two local facts of the fibre `t = 0` of the no-chain complex `C_∅`

Manuscript `diophantine_zq.tex`, tex 3917–3918: "The equality in global cohomology lifts to the
Selmer cone because the local degree-zero maps are onto and the degree-one maps inject", at an
address with no unused prime (tex 4150).

The proofs of `Ms2Heegner.stageFibre_honto`, `stageFibre_hinj` over the no-chain presentation: the
old local conditions (Kummer above `2N`, full elsewhere) satisfy the local facts modulo `t`
(`fibreLocal_stageCondsK`), and there is no chain place.

* `ncFibreLocal_famConds`, `ncFibreLocal_selData` (PROVED);
* **`ncFibre_honto`**, **`ncFibre_hinj`** (PROVED): exactly the fields `honto`, `hinj` of a
  retained stage of (4.5) over the fibre of `C_∅`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.R10Stages

open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.Ms2Heegner
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres famM0 famConds0 placeE famXE famEUE)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (N : NoChainPres C D F x Ψ)

/-- **The local facts modulo `t` at the old places of a positive stage** (tex 2743–2760,
3413–3438). PROVED. -/
theorem ncFibreLocal_famConds (t : ℕ) (v₀ : Places C.K (N.S₀ (t + 1))) :
    FibreLocal (tauS (t + 1)) ((famConds0 N (t + 1) (t + 1)).i v₀) := by
  let _ := acoefTop (t + 1)
  have := acoefTop_discrete (t + 1)
  let _ := ZInQ.Contrib.CloudB3E2.NormCochain.stageIsoA (t + 1)
  exact fibreLocal_stageCondsK (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K) (t + 1)
    (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) _ (N.ξ (t + 1)) (N.ψf (t + 1) (t + 1))
    (placesTwoN C.K ℓ) (N.hΨ (t + 1) (t + 1)) (StageRing (t + 1)) (tauS (t + 1)) (πS (t + 1))
    (πS_tau_mul _) (πS_sub _) v₀

/-- **The local facts modulo `t` for the Selmer data of `C_∅` at a positive stage**: at the old
places by `ncFibreLocal_famConds`; there is no chain place. PROVED. -/
theorem ncFibreLocal_selData [∀ s, DecidableEq (Places C.K (N.S₀ s))] (t : ℕ) :
    FibreLocal (tauS (t + 1)) (ncSelData N (t + 1)).ι := by
  refine FibreLocal.pi fun v => ?_
  rcases v with v₀ | j
  · exact ncFibreLocal_famConds N t v₀
  · exact j.1.elim

/-- **The local degree-zero maps of the fibre `t = 0` of `C_∅` are onto** (tex 3917–3918).
PROVED. -/
theorem ncFibre_honto [∀ s, DecidableEq (Places C.K (N.S₀ s))] (s : ℕ) :
    ∀ c : (ncFibreData N s).L.X 0, (ncFibreData N s).L.d 0 1 rfl c = 0 →
      ∃ w : (ncFibreData N s).U.X 0, (ncFibreData N s).U.d 0 1 rfl w = 0 ∧
        (ncFibreData N s).ι.f 0 0 rfl w = c := by
  cases s with
  | zero =>
    let _ := (fib0 0).toAlgebra
    intro c _
    exact ⟨0, map_zero _, (map_zero _).trans (bc_zero_eq_zero (fib0 0) c).symm⟩
  | succ t =>
    let _ := (fib0 (t + 1)).toAlgebra
    exact FibreLocal.bc_honto (fib0 (t + 1)) (fib0_surjective _) (tauS (t + 1)) (ker_fib0 _)
      (ncFibreLocal_selData N t)

/-- **The local degree-one maps of the fibre `t = 0` of `C_∅` inject** (tex 3917–3918). PROVED. -/
theorem ncFibre_hinj [∀ s, DecidableEq (Places C.K (N.S₀ s))] (s : ℕ) :
    ∀ u : (ncFibreData N s).U.X 1, (ncFibreData N s).U.d 1 2 rfl u = 0 →
      (∃ c : (ncFibreData N s).L.X 0,
        (ncFibreData N s).ι.f 1 1 rfl u = (ncFibreData N s).L.d 0 1 rfl c) →
      ∃ w : (ncFibreData N s).U.X 0, (ncFibreData N s).U.d 0 1 rfl w = u := by
  cases s with
  | zero =>
    let _ := (fib0 0).toAlgebra
    intro u _ _
    exact ⟨0, (map_zero _).trans (bc_zero_eq_zero (fib0 0) u).symm⟩
  | succ t =>
    let _ := (fib0 (t + 1)).toAlgebra
    exact FibreLocal.bc_hinj (fib0 (t + 1)) (fib0_surjective _) (tauS (t + 1)) (ker_fib0 _)
      (ncFibreLocal_selData N t)

end ZInQ.Contrib.OneProof.R10Stages
