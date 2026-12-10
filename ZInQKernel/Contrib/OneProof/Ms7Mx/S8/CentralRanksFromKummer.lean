import ZInQKernel.Contrib.OneProof.GenuineSelmerB.CentralAug
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.SwitchCoreS8

/-!
# The central ranks of the retained S8 complex

In Lemma 8.11 (tex 4350–4369), the rational Kummer comparison computes the ranks
of the central fibre of the same finite-free primitive complex used for the start
stage. These maps are obtained by localizing the limit matrices and reducing at `(t)`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

open Filter
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Rings
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmerB
open ZInQ.Contrib.OneProof.MsProp96 (fcMap)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView

variable {K₀ : CochainComplex (ModuleCat.{0} ℚ_[2]) ℤ}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}

/-- The ranks computed by the central Kummer comparison belong to the
localized limit complex itself. -/
theorem centralRanks_limCxOf {m0 m1 m2 : ℕ} (c : ℕ → ChainMat LamI m0 m1 m2)
    (f : FrobSeq LamI) (n : ℕ)
    (hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n)
    (h : CentralKummerDims (fourMap rhoT (baseCx c hU f n hs)) K₀) :
    CentralRanks (fourMap rhoT (fcMap (limCxOf c hU f n hs) (algebraMap Lambda LambdaT))) := by
  change CentralRanks (fourMap rhoT (baseCx c hU f n hs))
  exact centralRanks_of_kummer h

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {F : Family} {x : Addr F.b}

/-- The chain start and the Kummer comparison use the same central model. -/
theorem chainCentralRanks_of_kummer (V : ChainData C F x U hU)
    (h : CentralKummerDims (fourMap rhoT (baseCx V.model hU V.f V.ps.length V.hs)) K₀) :
    CentralRanks (fourMap rhoT (fcMap V.X (algebraMap Lambda LambdaT))) :=
  centralRanks_limCxOf V.model V.f V.ps.length V.hs h

/-- The no-chain start and the Kummer comparison use the same central model. -/
theorem noChainCentralRanks_of_kummer (N : NoChainCoreV C F x U hU)
    (h : CentralKummerDims (fourMap rhoT (baseCx N.model hU N.f 0 N.hs)) K₀) :
    CentralRanks (fourMap rhoT (fcMap (noChainXS8 N) (algebraMap Lambda LambdaT))) :=
  centralRanks_limCxOf N.model N.f 0 N.hs h

end ZInQ.Contrib.OneProof.Ms7Mx.S8
