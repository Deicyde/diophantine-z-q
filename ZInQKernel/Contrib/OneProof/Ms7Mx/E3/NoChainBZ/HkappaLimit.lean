import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HkappaT
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.NoChainFinal

/-!
# Rank 10: the no-chain stage families and the limit relation `hJ`

On a `U`-large set `Gs` of positive retained stages of a no-chain presentation `N`, the stage maps
`stageFam s` (`stageMap` at `s = t + 1`), their stage parts `stageTFam s` (`stageT`), and stage cone
packages `stagePkg s` exporting `P.f1 = fM1 (stageFam s)` (from `stageP`):

* `stageFam`, `stageTFam`, `stageFam_factor` (the `hf` of `ulimVec_jay_eq`);
* `exists_stagePkg`, `stagePkg`, `stagePkg_qd`, `stagePkg_f1`;
* `jayRaw` (lifts of the stage Kummer coordinates `stageT (1 ⊗ x)`) and `jayRaw_spec`;
* **`noChainD_hJ`**: the `U`-limit of `jayRaw` is `(noChainD …).f₁ κ` plus a limit boundary
  (`ulimVec_jay_eq`), for the model Kummer cycle `κ` of the Kummer Selmer cocycle `x`;
* **`noChainD_hq'`**: the disk condition of the same package.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open NumberField IsDedekindDomain CategoryTheory Filter Matrix
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcBlock bcCx bcHom Rz fib0)
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.RC.Local
open ZInQ.Manuscript.RC.CoefModules (FullTorsion ActualConj KS)
open ZInQ.Manuscript.RC.CalPoint
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 ZInQ.Contrib.OneProof.Ms3StageInverseD2
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre (ConeHEquiv lin mlim fM1)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres cx0)

attribute [local instance] ZInQ.Manuscript.RC.LambdaCoef.levTop
  ZInQ.Manuscript.RC.LambdaCoef.continuousSMul_lev

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F 0 G.toFamily)
  {hFull : ∀ n : ℕ, FullTorsion C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (2 ^ n)}
  (hP : ZInQ.Contrib.OneProof.Ms3StageMaps.KummerPerfect (placesTwoN C.K ℓ)
    ((Ecurve ℓ).baseChange C.K) hFull)
  {m0 m1 m2 : ℕ} {Gs : Set ℕ} (hpos : ∀ s ∈ Gs, 0 < s)
  (st : ∀ s, s ∈ Gs → CMState m0 m1 m2 (cx0 N s) 0) (hS : ∀ s, placesTwoN C.K ℓ ⊆ N.S₀ s)
  [∀ s, Fintype (Places C.K (N.S₀ s))]

/-- **The stage maps at the retained stages** (`stageMap` at `s = t + 1`). Kind: definition. -/
def stageFam : ∀ s (h : s ∈ Gs), GHom (bcBlock (algebraMap ℤ_[2] (Rz s))
    (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).toGCx (fibBlock (st s h)).toGCx
  | 0, h => absurd (hpos 0 h) (lt_irrefl 0)
  | t + 1, h => stageMap N hP t (hS (t + 1)) (st (t + 1) h)

/-- **Their stage parts** (`stageT` at `s = t + 1`). Kind: definition. -/
def stageTFam : ∀ s (h : s ∈ Gs),
    (bcCx (Rz s) (selCx (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData
      (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) hFull))).toCC ⟶
      (fibBlock (st s h)).toGCx.toCC
  | 0, h => absurd (hpos 0 h) (lt_irrefl 0)
  | t + 1, h => stageT N t (hS (t + 1)) (st (t + 1) h)

/-- The stage maps factor through the Kummer comparison (`stageMap_factor`). Kind: PROVED. -/
theorem stageFam_factor : ∀ s (h : s ∈ Gs),
    GHom.toCC (stageFam N hP hpos st hS s h) =
      GHom.toCC (blockG s (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)) ≫
        GHom.toCC (bcHom (Rz s) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)) ≫
          stageTFam (hFull := hFull) N hpos st hS s h
  | 0, h => absurd (hpos 0 h) (lt_irrefl 0)
  | t + 1, h => stageMap_factor (N := N) (hP := hP) (n := t) (hS := hS (t + 1)) (st := st (t + 1) h)

variable [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion C.K (placesTwoN C.K ℓ)
    ((Ecurve ℓ).baseChange C.K)]
  (h788 : NekovarProp788ii C.K) (hcm : IsTotallyComplex C.K) (hSfin : (placesTwoN C.K ℓ).Finite)
  (habove : ∀ v : HeightOneSpectrum (𝓞 C.K), 2 ∈ v.asIdeal → v ∈ placesTwoN C.K ℓ)
  (hS' : ∀ s, (N.S₀ s).Finite)
  (w wb : ∀ s, Places C.K (N.S₀ s)) (hw : ∀ s, (w s).1 ∉ placesTwoN C.K ℓ)
  (hwb : ∀ s, (wb s).1 ∉ placesTwoN C.K ℓ)
  (hpair : ∀ s (q : NewPlaces C.K (placesTwoN C.K ℓ) (N.S₀ s)), q.1 = (w s).1 ∨ q.1 = (wb s).1)
  (hne : ∀ s, (w s).1 ≠ (wb s).1) (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
  (Cc : ActualConj C.K (placesTwoN C.K ℓ)) (r : ℕ → ℕ) (hr : ∀ s, (r s).Prime)
  (hr2 : ∀ s, r s ≠ 2) (hfix : ∀ s, FrobQFixes C (r s))
  (hpl : ∀ s, SplitPair Cc.κ (r s) (w s).1 (wb s).1)

include h788 hcm hSfin habove hS' w wb hw hwb hpair hne h28 hI Cc hr hr2 hfix hpl in
/-- **A stage cone package exporting its `f₁`** at every retained stage (`stageP`). Kind: PROVED. -/
theorem exists_stagePkg : ∀ s (h : s ∈ Gs),
    ∃ P : ConeHEquiv (Rz s) (Fin 2 ⊕ Fin 2)
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d0
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d1
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d2
      (fibBlock (st s h)).d0 (fibBlock (st s h)).d1 (fibBlock (st s h)).d2,
      P.qd = ZInQ.Contrib.CloudB3RC53.CommonCoordinate.twoPlaceBlock
        (movFr C s (fib0 s) (r s)) (r s : Rz s) 1 1 ∧ P.f1 = fM1 (stageFam N hP hpos st hS s h)
  | 0, h => absurd (hpos 0 h) (lt_irrefl 0)
  | n + 1, h => by
    classical
    let _ : TopologicalSpace (Rz (n + 1)) := ⊥
    have : DiscreteTopology (Rz (n + 1)) := ⟨rfl⟩
    have := ZInQ.Contrib.OneProof.Ms3StageInverse.injective_rz (n + 1)
    have : Finite (LevMod C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (n + 1)) :=
      finite_levMod _ (n + 1)
    have : Module.Free (Rz (n + 1))
        (LevMod C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (n + 1)) :=
      movM_free C (n + 1) (fib0 (n + 1))
    exact stageP N hP n (hS (n + 1)) (st (n + 1) h) h788 hcm hSfin habove (hS' (n + 1))
      (w (n + 1)) (wb (n + 1)) (hw (n + 1)) (hwb (n + 1)) (hpair (n + 1)) (hne (n + 1)) h28 hI Cc
      (hr (n + 1)) (hr2 (n + 1)) (hfix (n + 1)) (hpl (n + 1))

include h788 hcm hSfin habove hS' w wb hw hwb hpair hne h28 hI Cc hr hr2 hfix hpl in
/-- The chosen stage cone packages. Kind: definition. -/
def stagePkg (s : ℕ) (h : s ∈ Gs) :
    ConeHEquiv (Rz s) (Fin 2 ⊕ Fin 2)
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d0
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d1
      (bcBlock (algebraMap ℤ_[2] (Rz s)) (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP)).d2
      (fibBlock (st s h)).d0 (fibBlock (st s h)).d1 (fibBlock (st s h)).d2 :=
  Classical.choose (exists_stagePkg N hP hpos st hS h788 hcm hSfin habove hS' w wb hw hwb hpair hne
    h28 hI Cc r hr hr2 hfix hpl s h)

include h788 hcm hSfin habove hS' w wb hw hwb hpair hne h28 hI Cc hr hr2 hfix hpl in
theorem stagePkg_spec (s : ℕ) (h : s ∈ Gs) :
    (stagePkg N hP hpos st hS h788 hcm hSfin habove hS' w wb hw hwb hpair hne h28 hI Cc r hr hr2
      hfix hpl s h).qd = ZInQ.Contrib.CloudB3RC53.CommonCoordinate.twoPlaceBlock
        (movFr C s (fib0 s) (r s)) (r s : Rz s) 1 1 ∧
    (stagePkg N hP hpos st hS h788 hcm hSfin habove hS' w wb hw hwb hpair hne h28 hI Cc r hr hr2
      hfix hpl s h).f1 = fM1 (stageFam N hP hpos st hS s h) :=
  Classical.choose_spec (exists_stagePkg N hP hpos st hS h788 hcm hSfin habove hS' w wb hw hwb
    hpair hne h28 hI Cc r hr hr2 hfix hpl s h)

variable [DecidableEq C.K] {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
  {Rt : ℕ → (((Ecurve ℓ).baseChange C.K).baseChange (KS C.K (placesTwoN C.K ℓ))).toAffine.Point}
  (hR : IsGlobalDivTower ((Ecurve ℓ).baseChange C.K) Pt Rt)

variable (hFull)

omit [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion C.K (placesTwoN C.K ℓ)
  ((Ecurve ℓ).baseChange C.K)] in
open scoped Classical in
/-- **Lifts of the stage Kummer coordinates**: at a retained stage, a lift to `ℤ₂` of each
coordinate of `stageT (1 ⊗ x)`, `x` the Kummer Selmer cocycle of the tower; `0` elsewhere.
Kind: definition. -/
def jayRaw (s : ℕ) (i : Fin m0 ⊕ Unit ⊕ Fin m1) : ℤ_[2] :=
  if h : s ∈ Gs then
    (Ideal.Quotient.mk_surjective (I := ZInQ.Manuscript.RC.BaseZeroLimit.twoAdicStage s)
      (degVec1 (stageTFam (hFull := hFull) N hpos st hS s h) (oneT1 s (kx (hFull := hFull) hR)) i)).choose
  else 0

omit [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion C.K (placesTwoN C.K ℓ)
  ((Ecurve ℓ).baseChange C.K)] in
open scoped Classical in
/-- The lifts reduce to the stage Kummer coordinates. Kind: PROVED. -/
theorem jayRaw_spec (s : ℕ) (h : s ∈ Gs) (i : Fin m0 ⊕ Unit ⊕ Fin m1) :
    Ideal.Quotient.mk (ZInQ.Manuscript.RC.BaseZeroLimit.twoAdicStage s)
        (jayRaw N hFull hpos st hS hR s i) =
      degVec1 (stageTFam (hFull := hFull) N hpos st hS s h) (oneT1 s (kx (hFull := hFull) hR)) i := by
  rw [jayRaw, dite_eq_left_of_eq_true (eq_true h)]
  exact (Ideal.Quotient.mk_surjective (I := ZInQ.Manuscript.RC.BaseZeroLimit.twoAdicStage s)
    (degVec1 (stageTFam (hFull := hFull) N hpos st hS s h) (oneT1 s (kx (hFull := hFull) hR)) i)).choose_spec

omit [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion C.K (placesTwoN C.K ℓ)
  ((Ecurve ℓ).baseChange C.K)] in
/-- The lifts in the form `ulimVec_jay_eq` reads them. Kind: PROVED. -/
theorem jayRaw_toZModPow (s : ℕ) (h : s ∈ Gs) (i : Fin m0 ⊕ Unit ⊕ Fin m1) :
    PadicInt.toZModPow s (jayRaw N hFull hpos st hS hR s i) =
      ZInQ.Contrib.OneProof.Ms3StageInverse.rzEquivZMod s
        (degVec1 (stageTFam (hFull := hFull) N hpos st hS s h) (oneT1 s (kx (hFull := hFull) hR)) i) := by
  rw [← jayRaw_spec N hFull hpos st hS hR s h i]
  exact (RingHom.congr_fun (rzEquivZMod_algebraMap s) _).symm

/-- **The limit relation of the Kummer coordinates on the no-chain package** (`ulimVec_jay_eq`
with `T = stageT`, `hf = stageMap_factor`): the `U`-limit of `jayRaw` is `(noChainD …).f₁ κ`
plus a limit boundary. Kind: PROVED. -/
theorem noChainD_hJ (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    (c : ℕ → ChainMat LamI m0 m1 m2) (hG : Gs ∈ U)
    (hc : ∀ s (h : s ∈ Gs), c s = stageLift s (ZInQ.Contrib.OneProof.Ms7E9.st0Mat (st s h)))
    (κ : Fin (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).m0 ⊕ Unit ⊕
      Fin (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModel hP).m1 → ℤ_[2])
    (b : (CK (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) hFull).X 0)
    (hb : ((CK (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) hFull).d 0 1).hom b =
        ((GHom.toCC (ZInQ.Contrib.OneProof.Ms3StageMaps.kummerModelHom hP)).f 1).hom κ - kx (hFull := hFull) hR) :
    ∃ v, ZInQ.Manuscript.RC.Limits.ulimVec U (jayRaw N hFull hpos st hS hR) =
      (noChainD U hU _ c hG st hc (stagePkg N hP hpos st hS h788 hcm hSfin habove hS' w wb hw
        hwb hpair hne h28 hI Cc r hr hr2 hfix hpl)).f1 *ᵥ κ +
        mlim U hU (fun s => ((c s).d0.map PowerSeries.constantCoeff).map
          (PadicInt.toZModPow s)) *ᵥ v :=
  ulimVec_jay_eq (hP := hP) U hU c hG st hc
    (stagePkg N hP hpos st hS h788 hcm hSfin habove hS' w wb hw hwb hpair hne h28 hI Cc r hr hr2
      hfix hpl)
    (stageFam N hP hpos st hS)
    (fun s h => (stagePkg_spec N hP hpos st hS h788 hcm hSfin habove hS' w wb hw hwb hpair hne
      h28 hI Cc r hr hr2 hfix hpl s h).2)
    (stageTFam (hFull := hFull) N hpos st hS) (stageFam_factor N hP hpos st hS) hR κ b hb
    (jayRaw N hFull hpos st hS hR) (jayRaw_toZModPow N hFull hpos st hS hR)

omit [DecidableEq C.K] in
/-- **The disk condition of the same package** (as `exists_noChainD_hq`). Kind: PROVED. -/
theorem noChainD_hq' (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    (c : ℕ → ChainMat LamI m0 m1 m2) (hG : Gs ∈ U)
    (hc : ∀ s (h : s ∈ Gs), c s = stageLift s (ZInQ.Contrib.OneProof.Ms7E9.st0Mat (st s h)))
    (hT : ZInQ.Manuscript.RC.TateWiring.FrobeniusTrace (Ecurve ℓ))
    (hgood : ∀ s, ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) (r s)) {cE : ℕ}
    (hb : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (r s)) :
    LinearMap.ker (lin (noChainD U hU _ c hG st hc (stagePkg N hP hpos st hS h788 hcm hSfin
      habove hS' w wb hw hwb hpair hne h28 hI Cc r hr hr2 hfix hpl)).qd) = ⊥ := by
  refine noChainD_hq U hU _ c hG st hc _
    (fun s => ((r s : ℤ) * ((r s : ℤ) + 1 - (Ecurve ℓ).LFunction (r s))) ^ 2) (2 * cE + 1)
    (fun s h => ?_) (Filter.Eventually.of_forall fun s => not_dvd_moving_det (hr s) (hr2 s) (hb s))
  rw [(stagePkg_spec N hP hpos st hS h788 hcm hSfin habove hS' w wb hw hwb hpair hne h28 hI Cc r
    hr hr2 hfix hpl s h).1]
  exact det_twoPlaceBlock_movFr C s (fib0 s) hT (hr s) (hr2 s) (hgood s)

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
