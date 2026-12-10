import ZInQKernel.Contrib.OneProof.Ms3Eq35.RegOut.Out
import ZInQKernel.Contrib.OneProof.Ms74Final.Eq35
import ZInQKernel.Contrib.OneProof.Ms7E7.Intrinsic.Datum
import ZInQKernel.Contrib.OneProof.RC.Limits.ResidualBound

/-!
# Fixing the starting size in the outer argument for (3.5)

In `diophantine_zq.tex` (4936–4939), (5.1) gives a bounded sequence of minimal completed
model sizes. One size occurs on an outer-large set of that sequence. At those indices the
starting model is the ring-instance package's actual minimal model, including its class and
functional. The switches from this starting family and between subsequent configurations are
the arithmetic inputs from 4940–4953.

The final theorem produces (3.5) on the intrinsic odd filter, the target of
`RCLeavesMS78N6RFCoreS8PA.eq35I`. Its other premises are (4.6) and height-one regularity for
the same ring-instance package.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

open Filter ZInQ.Manuscript ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.MsEq35 (FO RingInstancePackage Eq46At)
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Manuscript.RC.Limits (ResidualRankCounts residualBoundConstant)
open ZInQ.Manuscript.RC.Uniform (exists_eventually_size_eq)
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.RC53Assist.OuterRealization (RetainedInstanceModel RetainedOuterModels
  RetainedOuterSwitchData)
open ZInQ.Contrib.OneProof.Ms3Eq35 (sigma_eqRec)
open ZInQ.Contrib.OneProof.Ms3Interface (OuterPinnedLarge)
open ZInQ.Contrib.OneProof.Ms3OddAppF (intrinsicData)
open ZInQ.Contrib.OneProof.Ms74Final (eq35Target_of_package_largeV outerValLarge_of_pinnedLarge)
open ZInQ.Contrib.OneProof.Ms7E6 (RegularityInputsILPUnit)
open ZInQ.Contrib.OneProof.Ms7E7 (intrinsicDataE7)

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- The minimal model has dimension at most the rank of degree one of the retained
four-term model. The two reductions remove `a 0` and `minRed.c` summands in degree one. -/
theorem minimalSize_le_retainedDegreeOne (pkg : RingInstancePackage W) (r : RingInstance W) :
    pkg.n r + 1 ≤ (pkg.inst r).data.a 1 := by
  let D := (pkg.inst r).data
  have htwo : D.reductionHyp.b + D.a 0 = D.a 1 := D.reductionHyp.red.hb1
  have hmin : D.reductionHyp.minRed.c + D.reductionHyp.minRed.k = D.reductionHyp.b :=
    D.reductionHyp.minRed.hck
  have hpos := D.reductionHyp.k_pos
  change D.reductionHyp.minRed.k - 1 + 1 ≤ D.a 1
  omega

section Outer

variable (pkg : RingInstancePackage W) {A : ℕ} (inst : ℕ → CompanionPair W A)
  {n : ℕ} (hn : ∀ᶠ j in (Filter.hyperfilter ℕ : Filter ℕ), pkg.n (inst j).toRingInstance = n)

/-- At the selected size, use the package's model. At other sizes use one model from the
large set, so the family is defined on every companion pair. -/
def outerStartAtSize (i : CompanionPair W A) : RetainedInstanceModel OO FO n := by
  classical
  let j₀ := hn.exists.choose
  have hj₀ : pkg.n (inst j₀).toRingInstance = n := hn.exists.choose_spec
  exact if hi : pkg.n i.toRingInstance = n then hi ▸ pkg.X i.toRingInstance
    else hj₀ ▸ pkg.X (inst j₀).toRingInstance

/-- The starting model at a pair of the selected size is the package's exact model. -/
theorem outerStartAtSize_sigma (i : CompanionPair W A) (hi : pkg.n i.toRingInstance = n) :
    (⟨n, outerStartAtSize pkg inst hn i⟩ : Σ m, RetainedInstanceModel OO FO m) =
      ⟨pkg.n i.toRingInstance, pkg.X i.toRingInstance⟩ := by
  unfold outerStartAtSize
  rw [dif_pos hi]
  exact sigma_eqRec hi _

/-- Use the package at the empty configuration and the supplied models at each nonempty
configuration of derivative primes. -/
def outerModelsAtSize {Pl : Type} (T : RetainedOuterModels OO FO (CompanionPair W A) Pl) :
    RetainedOuterModels OO FO (CompanionPair W A) Pl where
  nOf l := match l with
    | [] => n
    | p :: l => T.nOf (p :: l)
  model i l := match l with
    | [] => outerStartAtSize pkg inst hn i
    | p :: l => T.model i (p :: l)

end Outer

/-- The remaining switch data once the starting size has been fixed on the sequence.
The first step is required from `outerStartAtSize` and later steps use the supplied models
at the nonempty configurations. -/
def OuterSwitchesAtSize (pkg : RingInstancePackage W) (A : ℕ) : Prop :=
  ∀ (inst : ℕ → CompanionPair W A) {n : ℕ}
    (hn : ∀ᶠ j in (Filter.hyperfilter ℕ : Filter ℕ), pkg.n (inst j).toRingInstance = n),
    ∃ (Pl : Type) (T : RetainedOuterModels OO FO (CompanionPair W A) Pl),
      RetainedOuterSwitchData (Filter.hyperfilter ℕ) (2 : OO) (outerModelsAtSize pkg inst hn T) inst

/-- The bound on minimal sizes yields the exact starting pin on each outer-large set.
The bounded sizes of the individual models may vary with the companion pair. -/
theorem outerPinnedLarge_of_boundedSizes {pkg : RingInstancePackage W} {A : ℕ}
    (hsize : ∃ N : ℕ, ∀ i : CompanionPair W A, pkg.n i.toRingInstance ≤ N)
    (hswitch : OuterSwitchesAtSize pkg A) :
    OuterPinnedLarge pkg A := by
  intro inst
  obtain ⟨N, hN⟩ := hsize
  obtain ⟨n, -, hn⟩ := exists_eventually_size_eq (Filter.hyperfilter ℕ)
    (fun j => pkg.n (inst j).toRingInstance) N (fun j => hN (inst j))
  obtain ⟨Pl, T, hstep⟩ := hswitch inst hn
  exact ⟨Pl, outerModelsAtSize pkg inst hn T,
    hn.mono (fun j hj => outerStartAtSize_sigma pkg inst hn (inst j) hj), hstep⟩

/-- Equation (5.1) gives the starting size bound from the residual counts and the comparison
of the actual minimal models with the generic residual rank (tex 4633–4647). -/
theorem boundedSizes_of_residualCounts {pkg : RingInstancePackage W} {A : ℕ}
    (N : ℕ) (R : CompanionPair W A → ResidualRankCounts)
    (hN : ∀ i, (R i).N = N) (hA : ∀ i, (R i).A = A) (hD : ∀ i, (R i).D = ∅)
    (hcompare : ∀ i, pkg.n i.toRingInstance + 1 ≤ (R i).genericRank) :
    ∀ i, pkg.n i.toRingInstance ≤ residualBoundConstant (2 * N).primeFactors.card A 0 := by
  intro i
  have h := (R i).genericRank_le
  rw [hN i, hA i, hD i, Finset.card_empty] at h
  exact (Nat.le_succ _).trans ((hcompare i).trans h)

/-- Equation (3.5) at the intrinsic odd filter, from (4.6), height-one regularity, bounded
minimal model sizes, and the switches at the selected size. -/
theorem eq35Target_intrinsicE7_of_boundedSizes {Su : Finset ℕ}
    (hS : SupportSpec (intrinsicData W Su))
    (pkg : RingInstancePackage (intrinsicDataE7 W Su hS)) (C₀ : ℤ)
    (h46 : ∀ r, Eq46At (intrinsicDataE7 W Su hS) C₀ r (pkg.uprim r))
    (hreg : ∀ r : RingInstance (intrinsicDataE7 W Su hS),
      RegularityInputsILPUnit ℓ r.h r.k (pkg.uprim r))
    (hsize : ∀ A, ∃ N : ℕ, ∀ i : CompanionPair (intrinsicDataE7 W Su hS) A,
      pkg.n i.toRingInstance ≤ N)
    (hswitch : ∀ A, OuterSwitchesAtSize pkg A) :
    Eq35Target (intrinsicDataE7 W Su hS) :=
  eq35Target_of_package_largeV pkg C₀ h46 hreg fun A =>
    outerValLarge_of_pinnedLarge (outerPinnedLarge_of_boundedSizes (hsize A) (hswitch A))

/-- A bound on the degree-one retained ranks also gives the intrinsic odd-filter estimate. -/
theorem eq35Target_intrinsicE7_of_boundedRanks {Su : Finset ℕ}
    (hS : SupportSpec (intrinsicData W Su))
    (pkg : RingInstancePackage (intrinsicDataE7 W Su hS)) (C₀ : ℤ)
    (h46 : ∀ r, Eq46At (intrinsicDataE7 W Su hS) C₀ r (pkg.uprim r))
    (hreg : ∀ r : RingInstance (intrinsicDataE7 W Su hS),
      RegularityInputsILPUnit ℓ r.h r.k (pkg.uprim r))
    (hrank : ∀ A, ∃ N : ℕ, ∀ i : CompanionPair (intrinsicDataE7 W Su hS) A,
      (pkg.inst i.toRingInstance).data.a 1 ≤ N)
    (hswitch : ∀ A, OuterSwitchesAtSize pkg A) :
    Eq35Target (intrinsicDataE7 W Su hS) := by
  refine eq35Target_intrinsicE7_of_boundedSizes hS pkg C₀ h46 hreg ?_ hswitch
  intro A
  obtain ⟨N, hN⟩ := hrank A
  exact ⟨N, fun i => (Nat.le_succ _).trans
    ((minimalSize_le_retainedDegreeOne pkg i.toRingInstance).trans (hN i))⟩

end ZInQ.Contrib.OneProof.Ms7Mx.S8
