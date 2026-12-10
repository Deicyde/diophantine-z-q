import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.SwitchCoreS8
import ZInQKernel.Contrib.OneProof.MsProp96.StartFinite

/-! The localized start stage has one-dimensional fibre at `(t)` when
the central four-term complex has cohomology ranks `(0,1,1,0)`.
Thus at that prime the switching condition holds by the central argument
of Proposition 9.6 (tex 4928–4934). -/

noncomputable section

open Matrix Filter
open ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (TwoTermStage)
open ZInQ.Contrib.OneProof.GenuineSelmerB
open ZInQ.Contrib.OneProof.MsProp96
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open ZInQ.Manuscript.RC

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

local notation "tP" => Ideal.span {(PowerSeries.X : Lambda)}

private theorem rank_map_field {K L : Type} [Field K] [Field L] {i j : Type}
    [Fintype i] [Fintype j] (f : K →+* L) (M : Matrix i j K) :
    (M.map f).rank = M.rank := by
  apply le_antisymm
  · obtain ⟨a, b, h⟩ := (le_rank_iff_exists_minor (M.map f) _).1 le_rfl
    rw [Matrix.submatrix_map, ← RingHom.map_det] at h
    exact (le_rank_iff_exists_minor M _).2 ⟨a, b, fun hz => h (by rw [hz, map_zero])⟩
  · obtain ⟨a, b, h⟩ := (le_rank_iff_exists_minor M _).1 le_rfl
    refine (le_rank_iff_exists_minor (M.map f) _).2 ⟨a, b, ?_⟩
    rw [Matrix.submatrix_map, ← RingHom.map_det]
    exact fun hz => h (f.injective (hz.trans (map_zero f).symm))

/-- At `(t)` the start stage's kernel dimension is the central dimension of degree one.
The adapted middle block has the rank of the original middle differential. -/
theorem startStageAt_fiberDim_atT_of_centralRanks
    {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    (X : FourCx Lambda ι0 ι1 ι2 ι3) (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ ι3 ⊕ Unit)
    (z : ι1 → Lambda) (hz : X.d1 *ᵥ z = 0) (lamT : ι2 → LambdaT)
    (hlamT : lamT ᵥ* (fcMap X (algebraMap Lambda LambdaT)).d1 = 0)
    (hP : tP.height = 1) (m : ℕ)
    (h1 : Fintype.card ι1 = Fintype.card ι0 + (m + 1))
    (h2 : Fintype.card ι2 = Fintype.card ι3 + (m + 1))
    (hcent : CentralRanks (fourMap rhoT (fcMap X (algebraMap Lambda LambdaT))))
    (hne : uprimAt X σ z hz LambdaT (FractionRing Lambda) lamT hlamT ≠ 0) :
    (startStageAt tP X σ z hz lamT hlamT hP m h1 h2 hne).fiberDim (resAt tP) = 1 := by
  let C := fcMap X (algebraMap Lambda LambdaT)
  let cd := (uprimAt_cancel tP X σ z hz lamT hlamT hP m h1 h2 hne).some
  have heq : (C.d1.map (resAt tP)).map residueFieldEquiv.toRingHom = C.d1.map rhoT := by
    ext i j
    exact residueFieldEquiv_residue (C.d1 i j)
  have hcmp : (C.d1.map (resAt tP)).rank = (C.d1.map rhoT).rank :=
    (rank_map_field residueFieldEquiv.toRingHom _).symm.trans (congrArg Matrix.rank heq)
  have h0 : (C.d0.map rhoT).rank = Fintype.card ι0 := hcent.h0
  have hdim : (C.d0.map rhoT).rank + (C.d1.map rhoT).rank + 1 = Fintype.card ι1 :=
    hcent.h1
  have hrank : (cd.D.map (resAt tP)).rank = m := by
    rw [← cd.rank_map_d1 (resAt tP)]
    change (C.d1.map (resAt tP)).rank = m
    rw [hcmp]
    omega
  have hker := matrix_rank_add_finrank_ker (cd.D.map (resAt tP))
  rw [hrank, Fintype.card_fin] at hker
  change Module.finrank (ResAt tP) (LinearMap.ker (cd.D.map (resAt tP)).mulVecLin) = 1
  omega

section Slots

open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms2Switches ZInQ.Contrib.OneProof.Ms3Switches
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres noChainTieNq noChainTieQ)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
  {F : Family} {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}

/-- At the chain address the central rank calculation gives the
representative at `(t)` without constructing a switching chain. -/
theorem chainStartStage_atT (V : ChainData C F x U hU)
    (hcent : CentralRanks (fourMap rhoT (fcMap V.X (algebraMap Lambda LambdaT)))) :
    ∃ (lamT : cD2 V.m1 V.m2 0 → LambdaT) (hr : IsRepAt V.X V.start.lam.lam tP lamT),
      ∀ hne, (chainStartStageS8 V tP height_span_X hr hne).fiberDim (resAt tP) = 1 := by
  obtain ⟨lamT, hr⟩ := V.start.hrep tP height_span_X span_X_ne_span_two
  refine ⟨lamT, hr, fun hne => ?_⟩
  exact startStageAt_fiberDim_atT_of_centralRanks V.X _ _ _ lamT hr.1
    height_span_X V.m1 (card_cD1 V.m0 V.m1) (card_cD2 V.m1 V.m2) hcent hne

/-- The same central comparison for the no-chain core. -/
theorem noChainStartStage_atT (N : NoChainCoreV C F x U hU)
    (hcent : CentralRanks (fourMap rhoT (fcMap (noChainXS8 N) (algebraMap Lambda LambdaT)))) :
    ∃ (lamT : cD2 N.m1 N.m2 0 → LambdaT)
      (hr : IsRepAt (noChainXS8 N) N.start.lam.lam tP lamT),
      ∀ hne, (noChainStartStageS8 N tP height_span_X hr hne).fiberDim (resAt tP) = 1 := by
  obtain ⟨lamT, hr⟩ := N.start.hrep tP height_span_X span_X_ne_span_two
  refine ⟨lamT, hr, fun hne => ?_⟩
  exact startStageAt_fiberDim_atT_of_centralRanks (noChainXS8 N) _ _ _ lamT hr.1
    height_span_X N.m1 (card_cD1 N.m0 N.m1) (card_cD2 N.m1 N.m2) hcent hne

/-- Only primes away from `(t)` need a chain witness after the central comparison. -/
theorem chainSwitchLeavesS8_of_offT (V : ChainData C F x U hU)
    (hcent : CentralRanks (fourMap rhoT (fcMap V.X (algebraMap Lambda LambdaT))))
    (hoff : ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1),
      P ≠ Ideal.span {2} → P ≠ tP →
      ∃ (lamP : cD2 V.m1 V.m2 0 → Localization.AtPrime P) (h : IsRepAt V.X V.start.lam.lam P lamP),
        ∀ (hne : uprimAt V.X (σV V.m0 V.m1 V.m2) V.start.z V.start.hz (Localization.AtPrime P)
          (FractionRing Lambda) lamP h.1 ≠ 0),
        (chainStartStageS8 V P hP h hne).fiberDim (resAt P) ≠ 1 →
          Nonempty (BuiltNqChain P hP (chainStartStageS8 V P hP h hne) (fun _ => True)) ∨
            Nonempty (BuiltQChain P hP (chainStartStageS8 V P hP h hne) (fun _ => True))) :
    ChainSwitchLeavesS8 V := by
  intro P _ hP h2
  by_cases ht : P = tP
  · subst P
    obtain ⟨lamT, hr, hdim⟩ := chainStartStage_atT V hcent
    exact ⟨lamT, hr, fun hne hbad => (hbad (hdim hne)).elim⟩
  · exact hoff P hP h2 ht

/-- The tied switching source of the no-chain core likewise needs a
switching witness only away from `(t)`. -/
theorem noChainSwitchLeaves9S8_of_offT {D : RCData ℓ} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
    (Np : NoChainPres C D F x Ψ) [∀ s, DecidableEq (Places C.K (Np.S₀ s))]
    (N : NoChainCoreV C F x U hU)
    (hcent : CentralRanks (fourMap rhoT (fcMap (noChainXS8 N) (algebraMap Lambda LambdaT))))
    (hoff : ∀ (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1),
      P ≠ Ideal.span {2} → P ≠ tP →
      ∃ (lamP : cD2 N.m1 N.m2 0 → Localization.AtPrime P)
        (h : IsRepAt (noChainXS8 N) N.start.lam.lam P lamP),
        ∀ (hne : uprimAt (noChainXS8 N) (σV N.m0 N.m1 N.m2) N.start.z N.start.hz
          (Localization.AtPrime P) (FractionRing Lambda) lamP h.1 ≠ 0),
        (noChainStartStageS8 N P hP h hne).fiberDim (resAt P) ≠ 1 →
          Nonempty (BuiltNqChain P hP (noChainStartStageS8 N P hP h hne)
            (noChainTieNq Np U (P := P) (hP := hP))) ∨
          Nonempty (BuiltQChain P hP (noChainStartStageS8 N P hP h hne)
            (noChainTieQ Np U (P := P) (hP := hP)))) :
    NoChainSwitchLeaves9S8 Np N := by
  intro P _ hP h2
  by_cases ht : P = tP
  · subst P
    obtain ⟨lamT, hr, hdim⟩ := noChainStartStage_atT N hcent
    exact ⟨lamT, hr, fun hne hbad => (hbad (hdim hne)).elim⟩
  · exact hoff P hP h2 ht

end Slots

end ZInQ.Contrib.OneProof.Ms7Mx.S8
