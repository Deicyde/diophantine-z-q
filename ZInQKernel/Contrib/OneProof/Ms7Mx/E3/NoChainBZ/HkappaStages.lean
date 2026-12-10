import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HkappaLimit
import ZInQKernel.Contrib.OneProof.R10Stages.Tie

/-!
# Rank 10: the no-chain stage record with the Kummer cycle through `b′`

From any no-chain stage record `B₀` (retained models, Heegner inputs, anchor, …) and a global
division tower `Rt` of its base point `Pt`, the record `bpStageData B₀ hR` keeps every field of
`B₀` and replaces the Kummer cycles and their lifted coordinates by

* `J t := BP.ncJCycleBP …` (the image of `1 ⊗ x` under `bpkChain`, `x` the Kummer Selmer cocycle
  of the tower), and
* `jay t := jayRaw (t + 1) ∘ (equivFin)⁻¹` (lifts of `stageT (1 ⊗ x)`), with `hjay` from
  `stageT_eq` and `ncJCycleBP_triple`.

* `kx_closed`, `divQ_smul`, `kx_level` (PROVED): the inputs `hxd`, `hQ`, `hx` of `ncJCycleBP`;
* `stageVec_eq` (PROVED); **`bpStageData`** (definition).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open NumberField IsDedekindDomain CategoryTheory Filter Matrix TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcBlock bcCx bcHom Rz fib0 selBcEquiv)
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits
open ZInQ.Manuscript.RC.CoefModules (FullTorsion KS)
open ZInQ.Manuscript.RC.CalPoint
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres cx0)
open ZInQ.Contrib.OneProof.R10Stages (NoChainStageData ncSelData)

attribute [local instance] ZInQ.Manuscript.RC.LambdaCoef.levTop
  ZInQ.Manuscript.RC.LambdaCoef.continuousSMul_lev

open scoped Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F 0 G.toFamily)
  (hFull : ∀ n : ℕ, FullTorsion C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (2 ^ n))
  {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
  {Rt : ℕ → (((Ecurve ℓ).baseChange C.K).baseChange (KS C.K (placesTwoN C.K ℓ))).toAffine.Point}
  (hR : IsGlobalDivTower ((Ecurve ℓ).baseChange C.K) Pt Rt)

/-- The Kummer Selmer cocycle is a cocycle (the `hxd` of `ncJCycleBP`). Kind: PROVED. -/
theorem kx_closed :
    (selCx (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData (placesTwoN C.K ℓ)
      ((Ecurve ℓ).baseChange C.K) hFull)).d 1 2 rfl (kx (hFull := hFull) hR) = 0 :=
  (GCx.toCC_d_hom _ 1 2 rfl _).symm.trans
    (kummerSelmerCochain_closed (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) hFull hR)

section Points

open ZInQ.Manuscript ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (Lev projLev)
open ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Contrib.OneProof.Ms2Heegner

omit [(Ecurve ℓ).IsElliptic] in
include hR in
/-- The division point `Rt (t + 1)` divides `Pt` (the `hQ` of `ncJCycleBP`). Kind: PROVED. -/
theorem divQ_smul (t : ℕ) :
    ((2 ^ (t + 1) : ℕ) : ℤ) • (Rt (t + 1) : PtS C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K)) =
      inclK ((Ecurve ℓ).baseChange C.K) (placesTwoN C.K ℓ) Pt := by
  rw [natCast_zsmul]
  exact hR.two_pow_smul (t + 1)

attribute [local instance] ptSAction in
/-- The level-`s` reduction of the Kummer Selmer cocycle is the Kummer cocycle of the division
point (the `hx` of `ncJCycleBP`). Kind: PROVED. -/
theorem kx_level (t : ℕ) (g : GKS C.K (placesTwoN C.K ℓ)) :
    ((projLev (t + 1) (cfun (n := 1) (BP.selFst (kx (hFull := hFull) hR)) (fun _ => g)) :
      Lev C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (t + 1)) :
        PtS C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K)) =
      g • (Rt (t + 1) : PtS C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K)) - Rt (t + 1) :=
  rfl

end Points

variable {m0 m1 m2 : ℕ} {U : Ultrafilter ℕ} {c : ℕ → ChainMat LamI m0 m1 m2}
  {H : ZInQ.Manuscript.RC.PrintsArith.HeegnerPointData (Ecurve ℓ)} {L : ℤ}
  (B₀ : NoChainStageData N U c H Pt L) (hS : ∀ s, placesTwoN C.K ℓ ⊆ N.S₀ s)
  [∀ s, Fintype (Places C.K (N.S₀ s))] [∀ s, DecidableEq (Places C.K (N.S₀ s))]

open ZInQ.Manuscript ZInQ.Manuscript.RC.CoefModules in
/-- **The stage record with the Kummer cycle through `b′`**: every field of `B₀`, with the Kummer
cycles `ncJCycleBP` of the tower's Kummer Selmer cocycle and their lifted coordinates `jayRaw`.
Kind: definition. -/
def bpStageData : NoChainStageData N U c H Pt L :=
  { B₀ with
    J := fun t h => BP.ncJCycleBP N hFull t (hS (t + 1)) (subset_refl _) (B₀.I t h) Pt
      (kx (hFull := hFull) hR) (kx_closed hFull hR) (Rt (t + 1)) (divQ_smul hR t)
      (kx_level hFull hR t)
    jay := fun t _ k => jayRaw N hFull B₀.hpos B₀.st hS hR (t + 1)
      ((Fintype.equivFin (cD1 m0 m1 0)).symm k)
    hjay := fun t h k => by
      refine Eq.trans ?_ (jayRaw_spec N hFull B₀.hpos B₀.st hS hR (t + 1) h
        ((Fintype.equivFin (cD1 m0 m1 0)).symm k)).symm
      change _ = ((stageT N t (hS (t + 1)) (B₀.st (t + 1) h)).f 1).hom _ _
      rw [stageT_eq]
      rfl }

open ZInQ.Manuscript ZInQ.Manuscript.RC.CoefModules in
/-- **The limit Kummer coordinates of the stage data of `bpStageData` are `jayRaw`.**
Kind: PROVED. -/
theorem bpStages_jay (hh : F.h 0 = 1) (hL : L ≠ 0) :
    (ZInQ.Contrib.OneProof.R10Stages.noChainStages (bpStageData N hFull hR B₀ hS) hh hL).jay =
      jayRaw N hFull B₀.hpos B₀.st hS hR := by
  classical
  funext s a
  by_cases h : s ∈ B₀.Gs
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by have := B₀.hpos s h; omega⟩
    rw [ZInQ.Contrib.OneProof.R10Stages.noChainStages_jay (bpStageData N hFull hR B₀ hS) hh hL h a]
    change jayRaw N hFull B₀.hpos B₀.st hS hR (t + 1)
      ((Fintype.equivFin (cD1 m0 m1 0)).symm (Fintype.equivFin (cD1 m0 m1 0) a)) = _
    rw [Equiv.symm_apply_apply]
  · have h1 : jayRaw N hFull B₀.hpos B₀.st hS hR s a = 0 := by
      simp [jayRaw, h]
    rw [h1]
    simp [ZInQ.Contrib.OneProof.R10Stages.noChainStages,
      ZInQ.Contrib.OneProof.R10Stages.stagesOfRetainedOn, bpStageData, h]

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
