import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SmIotaPi
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SmIotaCoef
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SmIotaSel
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.FibreLev
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.OldCondPkFib
import ZInQKernel.Contrib.OneProof.Ms3StageInverseD1.SupportStage
import ZInQKernel.Contrib.OneProof.Ms3StageInverseD2.BridgeFull
import ZInQKernel.Contrib.OneProof.Ms3StageInverseChain.ChainCond

/-!
# si · `sm_ι_factor`: the components of `b′ : selCx movDpFull → selCx (stageFibreData P s)`

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5342). On the fibre `t = 0` of the stage
`s = n + 1`, the full model of the moving switch (D2's `movDpFull`, over the Kummer support `S`,
with the new places `S s ∖ S`) maps to the stage data (`stageFibreData`) place by place:

* on the global cochains and at every place, the inverse of the coefficient identification
  `ℤ/2^s ⊗ C^•(G, M_s) ≅ C^•(G, T/2^s)` (`fibreLevEquiv`, `coefNInv`);
* the places of the stage are matched with the places of the model by `srcIdx`: an old place of
  `S` to itself, an old place outside `S` to the new place it is, a place of the chain to its
  place in `S`;
* on the conditions: D3's `oldCondMap` at the old places of `S`, D4's chain maps at the places of
  the chain, and the identification of the full condition at the old places outside `S`.

Kinds: definitions and PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (Lev TateS projLev levTop continuousSMul_lev)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (idGHom)
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 Rz bcCx bcHom)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (oldCondMap KummerPkInput ChainInput fib0_algebraMap fib0_t
  famCond piProj stageCoef famMk stageTors)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod kummerCondsMod kummerRed)
open scoped PowerSeries.WithPiTopology

attribute [local instance] levTop continuousSMul_lev
  ZInQ.Contrib.OneProof.Ms3StageInverseChain.fibAlg

/-! ### The full condition at an old place outside the Kummer support -/

section Cast

variable {K : Type} [Field K] [NumberField K] {S' : Set (HeightOneSpectrum (𝓞 K))}
  {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (GKS K S') M] [SMulCommClass (GKS K S') k M] [TopologicalSpace M]
  [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul (GKS K S') M] {w : Places K S'}

/-- Transport of a condition complex along an equality of conditions. Definition. -/
def condCast {c c' : CondAt K S' k M w} (h : c = c') : GHom c.U c'.U := by
  subst h
  exact idGHom c.U

theorem condCast_bijective {c c' : CondAt K S' k M w} (h : c = c') (n : ℤ) :
    Function.Bijective ((condCast h).f n n rfl) := by
  subst h
  exact ⟨fun a b hab => hab, fun b => ⟨b, rfl⟩⟩

theorem condCast_i {c c' : CondAt K S' k M w} (h : c = c') (n : ℤ) (z : c.U.X n) :
    c'.i.f n n rfl ((condCast h).f n n rfl z) = c.i.f n n rfl z := by
  subst h
  rfl

end Cast

/-! ### The stage -/

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (hh : Fam.h x = 1) (hSs : S ⊆ P.S (n + 1))

/-- The coefficients of the model: `T/2^s` with `G_{K, S s}` acting through the inflation. -/
abbrev LevI : Type :=
  ResMod (inflMap C.K hSs) (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1))

/-- **The fibre identification** `ℤ/2^s ⊗ M_s ≅ T/2^s` (`fibreLevEquiv`). Definition. -/
abbrev fibE : Rz (n + 1) ⊗[StageRing (n + 1)] famM P (n + 1) (n + 1) ≃ₗ[Rz (n + 1)]
    LevI P n hSs :=
  fibreLevEquiv P hFull (n + 1)

include hh in
theorem fibE_smul (g : GKS C.K (P.S (n + 1))) (m : famM P (n + 1) (n + 1)) :
    fibE P hFull n hSs (1 ⊗ₜ (g • m)) = g • fibE P hFull n hSs (1 ⊗ₜ m) :=
  fibreLevEquiv_smul P hFull (n + 1) hh hSs g 1 m

/-- **The fibre identification on the stage coefficients is D1's reduction.** PROVED. -/
theorem fibE_stageCoef (y : TateS C.K S ((Ecurve ℓ).baseChange C.K)) :
    fibE P hFull n hSs (1 ⊗ₜ stageCoef P hFull (n + 1) y) = kummerRed (n + 1) y := by
  have e : stageCoef P hFull (n + 1) y =
      stageTensorEquiv P hFull (n + 1) (1 ⊗ₜ projLev (n + 1) y) := by
    change famMk P (n + 1) (1 ⊗ₜ[ℤ] stageTors P hFull (n + 1) (projLev (n + 1) y)) =
      famMk P (n + 1) (ZInQ.Manuscript.RC.Limits.stageEquiv (n + 1) 1 ⊗ₜ[ℤ]
        stageTors P hFull (n + 1) (projLev (n + 1) y))
    rw [map_one]
  rw [e]
  refine (fibreLevEquiv_tmul P hFull (n + 1) 1 1 _).trans ?_
  rw [map_one, mul_one]
  rfl

/-- **`b′` on the global cochains.** Definition. -/
abbrev bG : GHom (natCx (contCochains (Rz (n + 1)) (GKS C.K (P.S (n + 1))) (LevI P n hSs)))
    (bcCx (Rz (n + 1)) (natCx (contCochains (StageRing (n + 1)) (GKS C.K (P.S (n + 1)))
      (famM P (n + 1) (n + 1))))) :=
  coefNInv (Rz (n + 1)) (fibE P hFull n hSs) (fibE_smul P hFull n hh hSs)

/-- **`b′` at a place `v`.** Definition. -/
abbrev bLoc (v : HeightOneSpectrum (𝓞 C.K)) :
    GHom (natCx (contCochains (Rz (n + 1)) (Gloc C.K v)
        (ResMod (locMap C.K (P.S (n + 1)) v) (LevI P n hSs))))
      (bcCx (Rz (n + 1)) (natCx (contCochains (StageRing (n + 1)) (Gloc C.K v)
        (ResMod (locMap C.K (P.S (n + 1)) v) (famM P (n + 1) (n + 1)))))) :=
  coefNInv (Rz (n + 1)) (M₁ := ResMod (locMap C.K (P.S (n + 1)) v) (famM P (n + 1) (n + 1)))
    (M₂ := ResMod (locMap C.K (P.S (n + 1)) v) (LevI P n hSs)) (fibE P hFull n hSs)
    (fun h m => fibE_smul P hFull n hh hSs (locMap C.K (P.S (n + 1)) v h) m)

theorem bLoc_bijective (v : HeightOneSpectrum (𝓞 C.K)) (i : ℤ) :
    Function.Bijective ((bLoc P hFull n hh hSs v).f i i rfl) :=
  coefNInv_bijective (Rz (n + 1)) _ _ i

/-! ### The places -/

/-- The index of the stage places. -/
abbrev StIdx : Type := Places C.K (P.S₀ (n + 1)) ⊕ (P.ι × Bool)

/-- The index of the places of the model. -/
abbrev MdIdx : Type := Places C.K S ⊕ NewPlaces C.K S (P.S (n + 1))

open scoped Classical in
/-- **The matching of the places** (tex 5315–5318). Definition. -/
def srcIdx (hpl : ∀ j, P.pl j ∈ S) : StIdx P n → MdIdx (S := S) P n
  | .inl v₀ => if h : v₀.1 ∈ S then .inl ⟨v₀.1, h⟩ else .inr ⟨v₀.1, P.hS (n + 1) v₀.2, h⟩
  | .inr j => .inl ⟨P.pl j, hpl j⟩

/-- The local complexes of the model. -/
abbrev AL : Places C.K S → GCx (Rz (n + 1)) := fun v =>
  localCx (Rz (n + 1)) (GKS C.K (P.S (n + 1))) (fun v : Places C.K S => Gloc C.K v.1)
    (fun v => locMap C.K (P.S (n + 1)) v.1) (LevI P n hSs) v

/-- The local complexes of the model at the new places. -/
abbrev BL : NewPlaces C.K S (P.S (n + 1)) → GCx (Rz (n + 1)) := fun q =>
  natCx (contCochains (Rz (n + 1)) (Gloc C.K q.1) (ResMod (locMap C.K (P.S (n + 1)) q.1)
    (LevI P n hSs)))

/-- The local complexes of the stage. -/
abbrev CL : StIdx P n → GCx (StageRing (n + 1)) := fun w =>
  localCx (StageRing (n + 1)) (GKS C.K (P.S (n + 1)))
    (presGv C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1)))
    (presLoc C.K (P.S₀ (n + 1)) (P.S (n + 1)) (P.place (n + 1))) (famM P (n + 1) (n + 1)) w

/-- The condition complexes of the model at the old places. -/
abbrev AU : Places C.K S → GCx (Rz (n + 1)) :=
  (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1)).U

/-- The condition complexes of the stage. -/
abbrev CU : StIdx P n → GCx (StageRing (n + 1)) :=
  (presCondS C.K (P.S₀ (n + 1)) (P.S (n + 1)) (StageRing (n + 1)) (famM P (n + 1) (n + 1))
    (famConds P (n + 1) (n + 1)) (P.place (n + 1)) (famX P (n + 1) (n + 1))
    (famEU P (n + 1) (n + 1)) ∅).U

variable (hpl : ∀ j, P.pl j ∈ S)

include hFull hh in
open scoped Classical in
/-- **The components of `b′_L`.** Definition. -/
def bLw : (w : StIdx P n) →
    GHom (piCx (Sum.elim (AL P n hSs) (BL P n hSs))) (bcCx (Rz (n + 1)) (CL P n w))
  | .inl v₀ =>
    if h : v₀.1 ∈ S then
      gcomp (bLoc P hFull n hh hSs v₀.1)
        (piProj (Sum.elim (AL P n hSs) (BL P n hSs)) (.inl ⟨v₀.1, h⟩))
    else
      gcomp (bLoc P hFull n hh hSs v₀.1)
        (piProj (Sum.elim (AL P n hSs) (BL P n hSs)) (.inr ⟨v₀.1, P.hS (n + 1) v₀.2, h⟩))
  | .inr j =>
    gcomp (bLoc P hFull n hh hSs (P.pl j))
      (piProj (Sum.elim (AL P n hSs) (BL P n hSs)) (.inl ⟨P.pl j, hpl j⟩))

/-- **`b′_L`.** Definition. -/
def bL [Fintype (Places C.K (P.S₀ (n + 1)))] [Fintype P.ι] :
    GHom (prodCx (piCx (AL P n hSs)) (piCx (BL P n hSs))) (bcCx (Rz (n + 1)) (piCx (CL P n))) :=
  letI : DecidableEq (StIdx P n) := Classical.decEq _
  gcomp (piBcInv (Rz (n + 1)) (CL P n))
    (gcomp (piLift (bLw P hFull n hh hSs hpl)) (sumJoin (AL P n hSs) (BL P n hSs)))

open scoped Classical in
/-- At an old place outside `S` (so outside `P_K`), the stage condition is the full one. PROVED. -/
theorem famCond_full (v₀ : Places C.K (P.S₀ (n + 1))) (hP : v₀.1 ∉ P.Pk) :
    fullAt C.K (P.S (n + 1)) (StageRing (n + 1)) (famM P (n + 1) (n + 1))
      ⟨v₀.1, P.hS (n + 1) v₀.2⟩ = famCond P n v₀ := by
  unfold ZInQ.Contrib.OneProof.Ms7Mx.E4.famCond ZInQ.Contrib.CloudB3E2.NormCochain.condK
  split
  · contradiction
  · rfl

variable (hPk : P.Pk ⊆ S) (hkum : KummerPkInput P hFull n) (ch : ChainInput P hFull n hh hSs)

include hFull hh in
open scoped Classical in
/-- **The components of `b′_U`.** Definition. -/
def bUw : (w : StIdx P n) →
    GHom (piCx (Sum.elim (AU hFull n) (BL P n hSs))) (bcCx (Rz (n + 1)) (CU P n w))
  | .inl v₀ =>
    if h : v₀.1 ∈ S then
      gcomp ((oldCondMap P hFull n hh hSs hkum v₀).F.bc (fib0_algebraMap (n + 1))
          (fib0_t (n + 1)))
        (piProj (Sum.elim (AU hFull n) (BL P n hSs)) (.inl ⟨v₀.1, h⟩))
    else
      gcomp (bcHom (Rz (n + 1)) (condCast (famCond_full P n v₀ fun hP => h (hPk hP))))
        (gcomp (bLoc P hFull n hh hSs v₀.1)
          (piProj (Sum.elim (AU hFull n) (BL P n hSs)) (.inr ⟨v₀.1, P.hS (n + 1) v₀.2, h⟩)))
  | .inr j =>
    gcomp ((ch.F j).bc (fib0_algebraMap (n + 1)) (fib0_t (n + 1)))
      (piProj (Sum.elim (AU hFull n) (BL P n hSs)) (.inl ⟨P.pl j, hpl j⟩))

/-- **`b′_U`.** Definition. -/
def bU [Fintype (Places C.K (P.S₀ (n + 1)))] [Fintype P.ι] :
    GHom (prodCx (piCx (AU hFull n)) (piCx (BL P n hSs))) (bcCx (Rz (n + 1)) (piCx (CU P n))) :=
  letI : DecidableEq (StIdx P n) := Classical.decEq _
  gcomp (piBcInv (Rz (n + 1)) (CU P n))
    (gcomp (piLift (bUw P hFull n hh hSs hpl hPk hkum ch)) (sumJoin (AU hFull n) (BL P n hSs)))

end Stage

end ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota
