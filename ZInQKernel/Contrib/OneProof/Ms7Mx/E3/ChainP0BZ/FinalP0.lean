import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.ChainP0BZ.StageP0
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.NoChainFinal

/-!
# Rank 10, P₀: the chain stage families, their cone packages and the disk condition

On a `U`-large set `Gs` of positive stages, with stage Selmer data `Ds s` and retained models
`st s` of `selCx (Ds s)`, a support step `placesTwoN ⊆ S₀ s` whose new places are the moving pair
`w s, w̄ s` over the moving prime `r s`, and quasi-isomorphisms `bB s` from D2's full-condition
target onto the `t = 0` fibre of `selCx (Ds s)` (at P₀: the second support change followed by
`b′_P₀`):

* `stageFamP0`, `stageTFamP0`, `stageFamP0_factor` (the `hf` of `ulimVec_jay_eq`);
* `exists_stagePkgP0`, `stagePkgP0`, **`stagePkgP0_spec`** (`.qd` the two-place disk of the moving
  pair, `.f1 = fM1 (stageFamP0 s)`), from `stageP0` and D2's `movingSwitch_retract_frob`;
* **`chainD_hq`**: the disk condition of the `ℤ₂` package `noChainD` on these stage packages.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.ChainP0BZ

open NumberField IsDedekindDomain CategoryTheory Filter Matrix
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcBlock bcCx bcHom Rz fib0)
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.RC.Local
open ZInQ.Manuscript.RC.CoefModules (FullTorsion ActualConj)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 ZInQ.Contrib.OneProof.Ms3StageInverseD2
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre (ConeHEquiv lin fM1)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ (blockG fibData fibBlock noChainD noChainD_hq
  not_dvd_moving_det det_twoPlaceBlock_movFr)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] ZInQ.Manuscript.RC.LambdaCoef.levTop
  ZInQ.Manuscript.RC.LambdaCoef.continuousSMul_lev

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
  {hFull : ∀ n : ℕ, FullTorsion C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (2 ^ n)}
  (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect (placesTwoN C.K ℓ)
    ((Ecurve ℓ).baseChange C.K) hFull)
  {S₀ : ℕ → Set (HeightOneSpectrum (𝓞 C.K))} (hS : ∀ s, placesTwoN C.K ℓ ⊆ S₀ s)
  {Ds : ∀ s, SelData (StageRing s)} {m0 m1 m2 : ℕ} {Gs : Set ℕ} (hpos : ∀ s ∈ Gs, 0 < s)
  (st : ∀ s, s ∈ Gs → CMState m0 m1 m2 (selCx (Ds s)) 0)
  (bB : ∀ s, s ∈ Gs →
    ((selCx (movDpFull C.K (hS s) (Rz s)
      (LevMod C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) s)
      (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull s))).toCC ⟶
      (selCx (fibData (Ds s))).toCC))

/-- **The chain stage maps at the retained stages** (`stageMapP0`). Kind: definition. -/
def stageFamP0 (s : ℕ) (h : s ∈ Gs) : GHom (bcBlock (algebraMap ℤ_[2] (Rz s))
    (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).toGCx (fibBlock (st s h)).toGCx :=
  stageMapP0 hP s (hS s) (st s h) (bB s h)

/-- **Their stage parts** (`stageTP0`). Kind: definition. -/
def stageTFamP0 (s : ℕ) (h : s ∈ Gs) :
    (bcCx (Rz s) (selCx (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData
      (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) hFull))).toCC ⟶
      (fibBlock (st s h)).toGCx.toCC :=
  stageTP0 s (hS s) (st s h) (bB s h)

/-- The chain stage maps factor through the Kummer comparison (`stageMapP0_factor`).
Kind: PROVED. -/
theorem stageFamP0_factor (s : ℕ) (h : s ∈ Gs) :
    GHom.toCC (stageFamP0 hP hS st bB s h) =
      GHom.toCC (blockG s (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)) ≫
        GHom.toCC (bcHom (Rz s) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)) ≫
          stageTFamP0 hS st bB s h :=
  stageMapP0_factor hP s (hS s) (st s h) (bB s h)

variable [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion C.K (placesTwoN C.K ℓ)
    ((Ecurve ℓ).baseChange C.K)]
  (hbB : ∀ s (h : s ∈ Gs), QuasiIso (bB s h))
  (h788 : NekovarProp788ii C.K) (hcm : IsTotallyComplex C.K) (hSfin : (placesTwoN C.K ℓ).Finite)
  (habove : ∀ v : HeightOneSpectrum (𝓞 C.K), 2 ∈ v.asIdeal → v ∈ placesTwoN C.K ℓ)
  (hS' : ∀ s, (S₀ s).Finite)
  (w wb : ∀ s, Places C.K (S₀ s)) (hw : ∀ s, (w s).1 ∉ placesTwoN C.K ℓ)
  (hwb : ∀ s, (wb s).1 ∉ placesTwoN C.K ℓ)
  (hpair : ∀ s (q : NewPlaces C.K (placesTwoN C.K ℓ) (S₀ s)), q.1 = (w s).1 ∨ q.1 = (wb s).1)
  (hne : ∀ s, (w s).1 ≠ (wb s).1) (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
  (Cc : ActualConj C.K (placesTwoN C.K ℓ)) (r : ℕ → ℕ) (hr : ∀ s, (r s).Prime)
  (hr2 : ∀ s, r s ≠ 2) (hfix : ∀ s, FrobQFixes C (r s))
  (hpl : ∀ s, SplitPair Cc.κ (r s) (w s).1 (wb s).1)

include hpos hbB h788 hcm hSfin habove hS' w wb hw hwb hpair hne h28 hI Cc hr hr2 hfix hpl in
/-- **A stage cone package exporting its `f₁`** at every retained stage (`stageP0`, with the
retract of D2's `movingSwitch_retract_frob`). Kind: PROVED. -/
theorem exists_stagePkgP0 : ∀ s (h : s ∈ Gs),
    ∃ P : ConeHEquiv (Rz s) (Fin 2 ⊕ Fin 2)
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d0
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d1
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d2
      (fibBlock (st s h)).d0 (fibBlock (st s h)).d1 (fibBlock (st s h)).d2,
      P.qd = ZInQ.Contrib.CloudB3RC53.CommonCoordinate.twoPlaceBlock
        (movFr C s (fib0 s) (r s)) (r s : Rz s) 1 1 ∧ P.f1 = fM1 (stageFamP0 hP hS st bB s h)
  | 0, h => absurd (hpos 0 h) (lt_irrefl 0)
  | n + 1, h => by
    classical
    let _ : TopologicalSpace (Rz (n + 1)) := ⊥
    have : DiscreteTopology (Rz (n + 1)) := ⟨rfl⟩
    have := ZInQ.Contrib.OneProof.Ms3StageInverse.injective_rz (n + 1)
    have : Finite (Rz (n + 1)) := ZInQ.Contrib.OneProof.Ms3StageInverse.finite_rz (n + 1)
    have : Finite (LevMod C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (n + 1)) :=
      finite_levMod _ (n + 1)
    have : Module.Free (Rz (n + 1))
        (LevMod C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (n + 1)) :=
      movM_free C (n + 1) (fib0 (n + 1))
    have := hbB (n + 1) h
    have Rt := (movingSwitch_retract_frob C (n + 1) (fib0 (n + 1)) (hS (n + 1)) (w (n + 1))
      (wb (n + 1)) (hw (n + 1)) (hwb (n + 1))
      (oldΔ C.K (hS (n + 1)) (Rz (n + 1))
        (LevMod C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (n + 1))
        (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (n + 1)))
      h28 hI Cc (hr (n + 1)) (hr2 (n + 1)) (hfix (n + 1)) (hpl (n + 1))).some
    exact stageP0 hP (n + 1) (hS (n + 1)) (st (n + 1) h) (bB (n + 1) h) h788 (Nat.succ_pos n)
      hcm hSfin habove (hS' (n + 1)) (w (n + 1)) (wb (n + 1)) (hw (n + 1)) (hwb (n + 1))
      (hpair (n + 1)) (hne (n + 1)) _ (r (n + 1)) Rt

include hpos hbB h788 hcm hSfin habove hS' w wb hw hwb hpair hne h28 hI Cc hr hr2 hfix hpl in
/-- The chosen stage cone packages. Kind: definition. -/
def stagePkgP0 (s : ℕ) (h : s ∈ Gs) :
    ConeHEquiv (Rz s) (Fin 2 ⊕ Fin 2)
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d0
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d1
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d2
      (fibBlock (st s h)).d0 (fibBlock (st s h)).d1 (fibBlock (st s h)).d2 :=
  Classical.choose (exists_stagePkgP0 hP hS hpos st bB hbB h788 hcm hSfin habove hS' w wb hw hwb
    hpair hne h28 hI Cc r hr hr2 hfix hpl s h)

include hpos hbB h788 hcm hSfin habove hS' w wb hw hwb hpair hne h28 hI Cc hr hr2 hfix hpl in
/-- **The chosen packages: the two-place disk of the moving pair and `f₁ = fM1 (stageFamP0 s)`.**
Kind: PROVED. -/
theorem stagePkgP0_spec (s : ℕ) (h : s ∈ Gs) :
    (stagePkgP0 hP hS hpos st bB hbB h788 hcm hSfin habove hS' w wb hw hwb hpair hne h28 hI Cc r
      hr hr2 hfix hpl s h).qd = ZInQ.Contrib.CloudB3RC53.CommonCoordinate.twoPlaceBlock
        (movFr C s (fib0 s) (r s)) (r s : Rz s) 1 1 ∧
    (stagePkgP0 hP hS hpos st bB hbB h788 hcm hSfin habove hS' w wb hw hwb hpair hne h28 hI Cc r
      hr hr2 hfix hpl s h).f1 = fM1 (stageFamP0 hP hS st bB s h) :=
  Classical.choose_spec (exists_stagePkgP0 hP hS hpos st bB hbB h788 hcm hSfin habove hS' w wb hw
    hwb hpair hne h28 hI Cc r hr hr2 hfix hpl s h)

/-- **The disk condition of the `ℤ₂` package on the chain stage packages** (as
`noChainD_hq'`). Kind: PROVED. -/
theorem chainD_hq (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    (c : ℕ → ChainMat LamI m0 m1 m2) (hG : Gs ∈ U)
    (hc : ∀ s (h : s ∈ Gs), c s = stageLift s (ZInQ.Contrib.OneProof.Ms7E9.st0Mat (st s h)))
    (hT : ZInQ.Manuscript.RC.TateWiring.FrobeniusTrace (Ecurve ℓ))
    (hgood : ∀ s, ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) (r s)) {cE : ℕ}
    (hb : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (r s)) :
    LinearMap.ker (lin (noChainD U hU _ c hG st hc (stagePkgP0 hP hS hpos st bB hbB h788 hcm
      hSfin habove hS' w wb hw hwb hpair hne h28 hI Cc r hr hr2 hfix hpl)).qd) = ⊥ := by
  refine noChainD_hq U hU _ c hG st hc _
    (fun s => ((r s : ℤ) * ((r s : ℤ) + 1 - (Ecurve ℓ).LFunction (r s))) ^ 2) (2 * cE + 1)
    (fun s h => ?_) (Filter.Eventually.of_forall fun s => not_dvd_moving_det (hr s) (hr2 s) (hb s))
  rw [(stagePkgP0_spec hP hS hpos st bB hbB h788 hcm hSfin habove hS' w wb hw hwb hpair hne h28 hI
    Cc r hr hr2 hfix hpl s h).1]
  exact det_twoPlaceBlock_movFr C s (fib0 s) hT (hr s) (hr2 s) (hgood s)

end ZInQ.Contrib.OneProof.Ms7Mx.E3.ChainP0BZ
