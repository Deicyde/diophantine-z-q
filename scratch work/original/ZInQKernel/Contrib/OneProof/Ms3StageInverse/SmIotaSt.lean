import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SmIotaHf
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.Assembly
import ZInQKernel.Contrib.OneProof.Ms3StageInverseD2.MovingFrob

/-!
# si · `sm_ι_factor`: the stage bound

At the stage `n + 1`, E4's stage map `ι` is invertible on cohomology up to
`μ_sw · μ_c²`. Here `μ_sw = (r(r+1−a))²` is the disk bound of the moving-prime switch and
`μ_c = ∏ chainMu` is the chain bound. Proof: compose

* D1: the support change after the reduction is a quasi-isomorphism;
* D2: the switch bound, from the strict square, the two bridges and the Frobenius retract;
* b′: the bound `μ_c²` (`bP_gLamQI`);

and transport along `hf`.

* `discreteTopology_rz` (PROVED): the stage ring is discrete (`twoAdicStage_isOpen`);
* **`stage_gLamQI`** (PROVED).

Kinds: PROVED. The stage-level data (the moving prime `r`, its places `w`, `w̄`, the conjugation
`Cc`, the counted `MilneADT_I_2_8`, `IwasawaGenerators`, `NekovarProp788ii`, the trace
`FrobeniusTrace` (proved on main: `frobeniusTrace_proved`), and the placement facts) are binders,
discharged at the headline.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (Lev TateS levTop continuousSMul_lev HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 Rz)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (KummerPkInput ChainInput ChainKummerUnramified)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod kummerCondsMod supportStage_quasiIso
  supportSourceReduction_quasiIso finite_levMod)
open ZInQ.Contrib.OneProof.Ms3StageInverseD2 (movSw movBridge fullBridge movSquare
  movBridge_quasiIso fullBridge_isIso oldΔ dpSw movingSwitch_retract_frob movFr movFr_trace
  movFr_det movM_free)
open ZInQ.Contrib.OneProof.Ms3StageInverseChain (chainMu)
open scoped PowerSeries.WithPiTopology

attribute [local instance] levTop continuousSMul_lev
  ZInQ.Contrib.OneProof.Ms3StageInverseChain.fibAlg
  ZInQ.Contrib.OneProof.Ms3StageInverseD2.isOpenKer_one

/-- **The stage ring `ℤ₂/2^s` is discrete** (its ideal is open). PROVED. -/
theorem discreteTopology_rz (s : ℕ) : DiscreteTopology (Rz s) :=
  QuotientAddGroup.discreteTopology
    (N := (ZInQ.Manuscript.RC.BaseZeroLimit.twoAdicStage s).toAddSubgroup)
    (ZInQ.Manuscript.RC.BaseZeroLimit.twoAdicStage_isOpen s)

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (hh : Fam.h x = 1) (hSs : S ⊆ P.S (n + 1)) (hpl : ∀ j, P.pl j ∈ S)
  [Fintype (Places C.K (P.S₀ (n + 1)))] [Fintype P.ι]
  (hPk : P.Pk ⊆ S) (hkum : KummerPkInput P hFull n) (ch : ChainInput P hFull n hh hSs)

/-- **The stage bound** (tex 5315–5353): E4's `ι` at the stage `n + 1` is invertible on
cohomology up to `(r(r+1−a_r))² · μ_c²`. PROVED. -/
theorem stage_gLamQI (h788 : NekovarProp788ii C.K) (hcm : IsTotallyComplex C.K)
    (hSfin : S.Finite) (habove : ∀ v : HeightOneSpectrum (𝓞 C.K), 2 ∈ v.asIdeal → v ∈ S)
    (hS' : (P.S (n + 1)).Finite) (w wb : Places C.K (P.S (n + 1))) (hw : w.1 ∉ S)
    (hwb : wb.1 ∉ S) (hpair : ∀ q : NewPlaces C.K S (P.S (n + 1)), q.1 = w.1 ∨ q.1 = wb.1)
    (hne : w.1 ≠ wb.1) (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators) (Cc : ActualConj C.K S)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hfix : FrobQFixes C r)
    (hspl : SplitPair Cc.κ r w.1 wb.1)
    (hT : ZInQ.Manuscript.RC.TateWiring.FrobeniusTrace (Ecurve ℓ))
    (hgood : ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) r)
    (hSPk : ∀ v₀ : Places C.K (P.S₀ (n + 1)), v₀.1 ∈ S → v₀.1 ∈ P.Pk)
    (hleaf : ChainKummerUnramified P hFull) (hsrc : Function.Bijective (srcIdx P n hpl)) :
    GLamQI (iE4 P hFull n hh hSs hpl hPk hkum ch)
      ((((r : Rz (n + 1)) * ((r : Rz (n + 1)) + 1 -
          fib0 (n + 1) (stageC (n + 1) ((apE ℓ r : ℤ) : ℤ_[2])))) *
        ((r : Rz (n + 1)) * ((r : Rz (n + 1)) + 1 -
          fib0 (n + 1) (stageC (n + 1) ((apE ℓ r : ℤ) : ℤ_[2]))))) *
        ((∏ j : P.ι × Bool, algebraMap ℤ_[2] (Rz (n + 1)) (chainMu P S j)) *
          ∏ j : P.ι × Bool, algebraMap ℤ_[2] (Rz (n + 1)) (chainMu P S j))) Set.univ := by
  have : HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K) := ⟨hFull⟩
  have := discreteTopology_rz (n + 1)
  have := finite_rz (n + 1)
  have := injective_rz (n + 1)
  have : IsNoetherianRing (Rz (n + 1)) := Ideal.Quotient.isNoetherianRing _
  have := finite_levMod ((Ecurve ℓ).baseChange C.K) (S := S) (n + 1)
  have := movM_free C (S := S) (n + 1) (fib0 (n + 1))
  classical
  have hα : GLamQI (alphaS P hFull n hSs) (1 * 1) Set.univ :=
    GLamQI.comp
      (gLamQI_one_of_quasiIso _ (supportStage_quasiIso _ h788 hFull hSs (n + 1) n.succ_pos hcm
        hSfin habove hS') _)
      (gLamQI_one_of_quasiIso _ (supportSourceReduction_quasiIso _ hFull hSs hSfin (n + 1)) _)
  have := fullBridge_isIso C.K hSs (Rz (n + 1)) (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1))
    w wb hw hwb hpair hne (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1))
  have hσ := gLamQI_switch_of_square
    (movSw hSs (Rz (n + 1)) (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1)) w wb hw hwb
      (oldΔ C.K hSs (Rz (n + 1)) (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1))
        (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1))))
    (dpSw C.K hSs (Rz (n + 1)) (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1))
      (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1)))
    (movBridge C.K hSs (Rz (n + 1)) (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1)) w wb hw
      hwb hpair hne (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1)))
    (fullBridge C.K hSs (Rz (n + 1)) (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1)) w wb hw
      hwb hpair hne (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1)))
    (movSquare C.K hSs (Rz (n + 1)) (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1)) w wb hw
      hwb hpair hne (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1)))
    (movBridge_quasiIso C.K hSs (Rz (n + 1)) (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1))
      w wb hw hwb hpair hne (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1)))
    inferInstance (movFr C (n + 1) (fib0 (n + 1)) r) r
    (movFr_trace C (n + 1) (fib0 (n + 1)) hT hr hr2 hgood)
    (movFr_det C (n + 1) (fib0 (n + 1)) hr hr2)
    (movingSwitch_retract_frob C (n + 1) (fib0 (n + 1)) hSs w wb hw hwb
      (oldΔ C.K hSs (Rz (n + 1)) (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (n + 1))
        (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1))) h28 hI Cc hr hr2 hfix
      hspl).some
  have h := GLamQI.comp (bP_gLamQI P hFull n hh hSs hpl hPk hkum ch hSPk hleaf hsrc)
    (GLamQI.comp hσ hα)
  rw [one_mul, one_mul] at h
  exact gLamQI_congr (hf P hFull n hh hSs hpl hPk hkum ch) h

end Stage

end ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota
