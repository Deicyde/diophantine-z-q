import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BPCond
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.D3Gen
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SmIotaPi
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SmIotaCoef
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SmIotaSel
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.OldCondPkFib
import ZInQKernel.Contrib.OneProof.Ms3StageInverseD1.SupportStage
import ZInQKernel.Contrib.OneProof.Ms3StageInverseD2.BridgeFull

/-!
# Rank 10, no-chain `b′`: the components

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5342), at a no-chain presentation `N` of the
address `0` and the stage `s = n + 1`, on the fibre `t = 0`. The full model of the moving switch
(D2's `movDpFull` over the Kummer support `S ⊆ S₀(s)`, new places `S₀(s) ∖ S`) maps to the fibre of
the no-chain stage data place by place:

* on the global cochains and at every place, the inverse of the coefficient identification
  `ℤ/2^s ⊗ C^•(G, M_s) ≅ C^•(G, T/2^s)` (`fibE0`, the generic `fibreLevEquivG` at
  `stageTensorEquiv0`);
* the places of the stage are matched with those of the model by `srcIdx0` (an old place of `S` to
  itself, an old place outside `S` to the new place it is; there is no chain place);
* on the conditions: `oldCondMap0` at the old places of `S`, the identification of the full
  condition at the old places outside `S`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (Lev TateS projLev levTop continuousSMul_lev)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (idGHom)
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 Rz bcCx bcHom SelData.bc)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (fib0_algebraMap fib0_t piProj)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod kummerCondsMod kummerRed)
open ZInQ.Contrib.OneProof.Ms3StageInverse (gcomp)
open ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota (coefNInv sumJoin piBcInv)
open ZInQ.Contrib.OneProof.Ms3StageInverse.D3G (fibreLevEquivG fibreLevEquivG_tmul
  fibreLevEquivG_smul)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres famM0 famConds0 placeE famXE famEUE)
open scoped PowerSeries.WithPiTopology

attribute [local instance] levTop continuousSMul_lev

/-- The algebra `A_s → ℤ/2^s` of the fibre `t = 0`. Abbreviation. -/
abbrev fibAlg0 (s : ℕ) : Algebra (StageRing s) (Rz s) := (fib0 s).toAlgebra

attribute [local instance] fibAlg0

/-! ### Generic facts -/

section Cast

variable {K : Type} [Field K] [NumberField K] {S' : Set (HeightOneSpectrum (𝓞 K))}
  {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (GKS K S') M] [SMulCommClass (GKS K S') k M] [TopologicalSpace M]
  [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul (GKS K S') M] {w : Places K S'}

/-- Transport of a condition complex along an equality of conditions. Definition. -/
def condCast {c c' : CondAt K S' k M w} (h : c = c') : GHom c.U c'.U := by
  subst h
  exact idGHom c.U

end Cast

/-- The fibre `t = 0` of stage Selmer data, over `ℤ/2^s`. Abbreviation. -/
abbrev fibData {s : ℕ} (Dd : SelData (StageRing s)) : SelData (Rz s) :=
  letI := (fib0 s).toAlgebra
  SelData.bc (Rz s) Dd

/-! ### The stage -/

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F 0 Ψ)
  {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (hS : S ⊆ N.S₀ (n + 1))

/-- The coefficients of the model: `T/2^s` with `G_{K,S₀(s)}` acting through the inflation. -/
abbrev LevI0 : Type :=
  ResMod (inflMap C.K hS) (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1))

/-- The stage character, as a function into `A_s`. Definition. -/
def fibChi0 (g : GKS C.K (N.S₀ (n + 1))) : StageRing (n + 1) :=
  (ZInQ.Manuscript.RC.Limits.stageEquiv (n + 1)).symm
    ((N.alphaF (n + 1) (n + 1) (inflMap C.K (Set.Subset.refl (N.S₀ (n + 1))) g) :
      (ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef (n + 1))ˣ) :
      ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef (n + 1))

omit [(Ecurve ℓ).IsElliptic] in
theorem fibChi0_fib0 (g : GKS C.K (N.S₀ (n + 1))) : fib0 (n + 1) (fibChi0 N n g) = 1 :=
  fib0_alphaF0 N (n + 1) _

/-- The Galois action on `stageTensorEquiv0`. PROVED. -/
theorem stageTensorEquiv0_smul (g : GKS C.K (N.S₀ (n + 1))) (a : StageRing (n + 1))
    (l : Lev C.K S ((Ecurve ℓ).baseChange C.K) (n + 1)) :
    g • stageTensorEquiv0 N hFull (n + 1) (a ⊗ₜ[ℤ] l) =
      stageTensorEquiv0 N hFull (n + 1) ((fibChi0 N n g * a) ⊗ₜ[ℤ] (inflMap C.K hS g • l)) := by
  change g • famMk0 N (n + 1) (ZInQ.Manuscript.RC.Limits.stageEquiv (n + 1) a ⊗ₜ[ℤ]
      stageTors0 N hFull (n + 1) l) =
    famMk0 N (n + 1) (ZInQ.Manuscript.RC.Limits.stageEquiv (n + 1) (fibChi0 N n g * a) ⊗ₜ[ℤ]
      stageTors0 N hFull (n + 1) (inflMap C.K hS g • l))
  rw [smul_famMk0, map_mul, fibChi0, RingEquiv.apply_symm_apply,
    stageTors0_infl N hFull (n + 1) hS]

/-- **The fibre identification** `ℤ/2^s ⊗ M_s ≅ T/2^s`. Definition. -/
abbrev fibE0 : Rz (n + 1) ⊗[StageRing (n + 1)] famM0 N (n + 1) (n + 1) ≃ₗ[Rz (n + 1)]
    LevI0 N n hS :=
  fibreLevEquivG (n + 1) (stageTensorEquiv0 N hFull (n + 1))

theorem fibE0_smul (g : GKS C.K (N.S₀ (n + 1))) (m : famM0 N (n + 1) (n + 1)) :
    fibE0 N hFull n hS (1 ⊗ₜ (g • m)) = g • fibE0 N hFull n hS (1 ⊗ₜ m) :=
  fibreLevEquivG_smul (n + 1) (stageTensorEquiv0 N hFull (n + 1)) hS (fibChi0 N n)
    (stageTensorEquiv0_smul N hFull n hS) (fibChi0_fib0 N n) g 1 m

/-- **The fibre identification on the stage coefficients is D1's reduction.** PROVED. -/
theorem fibE0_stageCoef (y : TateS C.K S ((Ecurve ℓ).baseChange C.K)) :
    fibE0 N hFull n hS (1 ⊗ₜ stageCoef0 N hFull (n + 1) y) = kummerRed (n + 1) y := by
  have e : stageCoef0 N hFull (n + 1) y =
      stageTensorEquiv0 N hFull (n + 1) (1 ⊗ₜ projLev (n + 1) y) := by
    change famMk0 N (n + 1) (1 ⊗ₜ[ℤ] stageTors0 N hFull (n + 1) (projLev (n + 1) y)) =
      famMk0 N (n + 1) (ZInQ.Manuscript.RC.Limits.stageEquiv (n + 1) 1 ⊗ₜ[ℤ]
        stageTors0 N hFull (n + 1) (projLev (n + 1) y))
    rw [map_one]
  rw [e]
  refine (fibreLevEquivG_tmul (n + 1) (stageTensorEquiv0 N hFull (n + 1)) 1 1 _).trans ?_
  rw [map_one, mul_one]
  rfl

/-- **`b′` on the global cochains.** Definition. -/
abbrev bG0 : GHom (natCx (contCochains (Rz (n + 1)) (GKS C.K (N.S₀ (n + 1))) (LevI0 N n hS)))
    (bcCx (Rz (n + 1)) (natCx (contCochains (StageRing (n + 1)) (GKS C.K (N.S₀ (n + 1)))
      (famM0 N (n + 1) (n + 1))))) :=
  coefNInv (Rz (n + 1)) (fibE0 N hFull n hS) (fibE0_smul N hFull n hS)

/-- **`b′` at a place `v`.** Definition. -/
abbrev bLoc0 (v : HeightOneSpectrum (𝓞 C.K)) :
    GHom (natCx (contCochains (Rz (n + 1)) (Gloc C.K v)
        (ResMod (locMap C.K (N.S₀ (n + 1)) v) (LevI0 N n hS))))
      (bcCx (Rz (n + 1)) (natCx (contCochains (StageRing (n + 1)) (Gloc C.K v)
        (ResMod (locMap C.K (N.S₀ (n + 1)) v) (famM0 N (n + 1) (n + 1)))))) :=
  coefNInv (Rz (n + 1)) (M₁ := ResMod (locMap C.K (N.S₀ (n + 1)) v) (famM0 N (n + 1) (n + 1)))
    (M₂ := ResMod (locMap C.K (N.S₀ (n + 1)) v) (LevI0 N n hS)) (fibE0 N hFull n hS)
    (fun h m => fibE0_smul N hFull n hS (locMap C.K (N.S₀ (n + 1)) v h) m)

/-! ### The places -/

/-- The index of the stage places (no chain place). -/
abbrev StIdx0 : Type := Places C.K (N.S₀ (n + 1)) ⊕ (Empty × Bool)

/-- The index of the places of the model. -/
abbrev MdIdx0 : Type := Places C.K S ⊕ NewPlaces C.K S (N.S₀ (n + 1))

open scoped Classical in
/-- **The matching of the places** (tex 5315–5318). Definition. -/
def srcIdx0 : StIdx0 N n → MdIdx0 (S := S) N n
  | .inl v₀ => if h : v₀.1 ∈ S then .inl ⟨v₀.1, h⟩ else .inr ⟨v₀.1, v₀.2, h⟩
  | .inr j => j.1.elim

/-- The local complexes of the model at the old places. -/
abbrev AL0 : Places C.K S → GCx (Rz (n + 1)) := fun v =>
  localCx (Rz (n + 1)) (GKS C.K (N.S₀ (n + 1))) (fun v : Places C.K S => Gloc C.K v.1)
    (fun v => locMap C.K (N.S₀ (n + 1)) v.1) (LevI0 N n hS) v

/-- The local complexes of the model at the new places. -/
abbrev BL0 : NewPlaces C.K S (N.S₀ (n + 1)) → GCx (Rz (n + 1)) := fun q =>
  natCx (contCochains (Rz (n + 1)) (Gloc C.K q.1) (ResMod (locMap C.K (N.S₀ (n + 1)) q.1)
    (LevI0 N n hS)))

/-- The local complexes of the stage. -/
abbrev CL0 : StIdx0 N n → GCx (StageRing (n + 1)) := fun w =>
  localCx (StageRing (n + 1)) (GKS C.K (N.S₀ (n + 1)))
    (presGv C.K (N.S₀ (n + 1)) (N.S₀ (n + 1)) (placeE N (n + 1)))
    (presLoc C.K (N.S₀ (n + 1)) (N.S₀ (n + 1)) (placeE N (n + 1))) (famM0 N (n + 1) (n + 1)) w

/-- The condition complexes of the model at the old places. -/
abbrev AU0 : Places C.K S → GCx (Rz (n + 1)) :=
  (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1)).U

/-- The condition complexes of the stage. -/
abbrev CU0 : StIdx0 N n → GCx (StageRing (n + 1)) :=
  (presCondS C.K (N.S₀ (n + 1)) (N.S₀ (n + 1)) (StageRing (n + 1)) (famM0 N (n + 1) (n + 1))
    (famConds0 N (n + 1) (n + 1)) (placeE N (n + 1)) (famXE N (n + 1) (n + 1))
    (famEUE N (n + 1) (n + 1)) ∅).U

include hFull in
open scoped Classical in
/-- **The components of `b′_L`.** Definition. -/
def bLw0 : (w : StIdx0 N n) →
    GHom (piCx (Sum.elim (AL0 N n hS) (BL0 N n hS))) (bcCx (Rz (n + 1)) (CL0 N n w))
  | .inl v₀ =>
    if h : v₀.1 ∈ S then
      gcomp (bLoc0 N hFull n hS v₀.1)
        (piProj (Sum.elim (AL0 N n hS) (BL0 N n hS)) (.inl ⟨v₀.1, h⟩))
    else
      gcomp (bLoc0 N hFull n hS v₀.1)
        (piProj (Sum.elim (AL0 N n hS) (BL0 N n hS)) (.inr ⟨v₀.1, v₀.2, h⟩))
  | .inr j => j.1.elim

/-- **`b′_L`.** Definition. -/
def bL0 [Fintype (Places C.K (N.S₀ (n + 1)))] :
    GHom (prodCx (piCx (AL0 N n hS)) (piCx (BL0 N n hS)))
      (bcCx (Rz (n + 1)) (piCx (CL0 N n))) :=
  letI : DecidableEq (StIdx0 N n) := Classical.decEq _
  gcomp (piBcInv (Rz (n + 1)) (CL0 N n))
    (gcomp (piLift (bLw0 N hFull n hS)) (sumJoin (AL0 N n hS) (BL0 N n hS)))

variable (hPk : placesTwoN C.K ℓ ⊆ S)

include hFull hPk in
open scoped Classical in
/-- **The components of `b′_U`.** Definition. -/
def bUw0 : (w : StIdx0 N n) →
    GHom (piCx (Sum.elim (AU0 hFull n) (BL0 N n hS))) (bcCx (Rz (n + 1)) (CU0 N n w))
  | .inl v₀ =>
    if h : v₀.1 ∈ S then
      gcomp ((oldCondMap0 N hFull n hS v₀).F.bc (fib0_algebraMap (n + 1)) (fib0_t (n + 1)))
        (piProj (Sum.elim (AU0 hFull n) (BL0 N n hS)) (.inl ⟨v₀.1, h⟩))
    else
      gcomp (bcHom (Rz (n + 1)) (condCast (famCond0_full N n v₀ fun hP => h (hPk hP))))
        (gcomp (bLoc0 N hFull n hS v₀.1)
          (piProj (Sum.elim (AU0 hFull n) (BL0 N n hS)) (.inr ⟨v₀.1, v₀.2, h⟩)))
  | .inr j => j.1.elim

/-- **`b′_U`.** Definition. -/
def bU0 [Fintype (Places C.K (N.S₀ (n + 1)))] :
    GHom (prodCx (piCx (AU0 hFull n)) (piCx (BL0 N n hS)))
      (bcCx (Rz (n + 1)) (piCx (CU0 N n))) :=
  letI : DecidableEq (StIdx0 N n) := Classical.decEq _
  gcomp (piBcInv (Rz (n + 1)) (CU0 N n))
    (gcomp (piLift (bUw0 N hFull n hS hPk)) (sumJoin (AU0 hFull n) (BL0 N n hS)))

end Stage

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP
