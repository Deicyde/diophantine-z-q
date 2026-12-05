import ZInQKernel.Contrib.OneProof.R10Stages.ChainP0
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.ChainP0BZ.FinalP0
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.ChainP0BZ.HcP0
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.HkappaModel
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.JayLimit

/-!
# Rank 10: the chain-slot Kummer relation and slot model at the address `0`

On an address core `A` of the address `0` with the base point `Pt` along `U` (`hPt`), on its
`U`-good stages (`goodSet A Pt`, stage states `(A.pre.gs s _).st0`):

* **`chainJay_toZModPow`** (PROVED): the Kummer coordinates of `ChainP0.stagesP0 A Pt … J` are the
  stage Kummer coordinates `T (1 ⊗ x)` of the tower's Kummer Selmer cocycle, for any stage
  composite `bpk` with `J`'s triple `= bpk (1 ⊗ x)` and `T = bpk ≫ p`;
* **`exists_chModelData`** (PROVED): the slot-model data over the stage matrices `A.pre.mats`
  (the Kummer cycle, the cone package with disk condition and the Kummer relation of `stagesP0`),
  from the item-(2) chain stage packages on the `st0` lift `cP0` (only `d`-limits used).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open NumberField IsDedekindDomain CategoryTheory Filter Matrix TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.CalPoint
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.OneProof.MsHeegnerStages ZInQ.Contrib.OneProof.Ms2Heegner
open ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
open ZInQ.Contrib.OneProof.Ms4Final (AddrCore)
open ZInQ.Contrib.OneProof.R10Stages.ChainP0 (ChainJ goodSet stagesP0 stagesP0_jay jayOf
  jayOf_spec goodSet_eventually)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.ChainP0BZ (stagePkgP0 stagePkgP0_spec stageFamP0 stageTFamP0
  stageFamP0_factor chainD_hq cP0 cP0_spec mlim_d_eq)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 ZInQ.Contrib.OneProof.Ms3StageInverseD2
open ZInQ.Contrib.OneProof.Ms3StageMaps (kummerModel kummerModelHom KummerPerfect)
open scoped Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop E2ChainInputsS.neZero_d

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : Limits.MilneADT_I_2_8}
  {hI : Local.IwasawaGenerators} (A : AddrCore C D F 0 Ψ U hU h28 hI)
  {hFull : ∀ n : ℕ, FullTorsion C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) (2 ^ n)}
  {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point}
  {Rt : ℕ → (((Ecurve ℓ).baseChange C.K).baseChange (KS C.K (placesTwoN C.K ℓ))).toAffine.Point}
  (hR : IsGlobalDivTower ((Ecurve ℓ).baseChange C.K) Pt Rt)
  (hPt : ∀ᶠ s in (U : Filter ℕ),
    ∀ t (hs : t + 1 ∈ A.Gs), t + 1 = s → anchorBasePoint (A.I t hs).anchor = Pt)
  (hadm : ∀ t (hs : t + 1 ∈ A.Gs), (A.I t hs).datum.Admissible 1 (A.I t hs).d)
  (hspl : ∀ t (hs : t + 1 ∈ A.Gs), jacobiSym (A.I t hs).datum.DK (A.I t hs).d = 1)
  (hpos : ∀ s ∈ A.Gs, 0 < s) (J : ∀ t (hs : t + 1 ∈ A.Gs), ChainJ A Pt t hs)

/-- The stage states at the good stages, typed on the stage Selmer complexes. Definition. -/
abbrev stP0 (s : ℕ) (h : s ∈ goodSet A Pt) :
    CMState A.pre.m0 A.pre.m1 A.pre.m2 (selCx (stageSelData A.P s)) 0 :=
  (A.pre.gs s h.1).st0

/-- The degree-one component of the fibre retraction's projection (helper). PROVED (`rfl`). -/
theorem fibSelRetract_p_f1 {s m0 m1 m2 : ℕ} {D : SelData (StageRing s)}
    (st : CMState m0 m1 m2 (selCx D) 0) (z : (selCx (fibData D)).toCC.X 1) :
    ((GHom.toCC (fibSelRetract st).p).f 1).hom z = (CMState.fibre0 st).R.p.f 1 1 rfl
      ((letI := (fib0 s).toAlgebra; selBcEquiv (Rz s) D 1).symm z) := rfl

/-- The degree-one component of a graded map's cochain map (helper). PROVED (`rfl`). -/
theorem ghom_toCC_f1 {R : Type} [CommRing R] {X Y : GCx R} (g : GHom X Y) (y : X.toCC.X 1) :
    ((GHom.toCC g).f 1).hom y = g.f 1 1 rfl y := rfl

/-- **The chain Kummer coordinates are the stage Kummer coordinates of the tower's cocycle.**
Kind: PROVED. -/
theorem chainJay_toZModPow
    (bpk : ∀ s (_ : s ∈ goodSet A Pt), GHom (bcCx (Rz s) (selCx
      (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData (placesTwoN C.K ℓ)
        ((Ecurve ℓ).baseChange C.K) hFull))) (selCx (stageFibreData A.P s)))
    (hJ : ∀ t (hs : t + 1 ∈ goodSet A Pt),
      (((J t hs.1).jG, (J t hs.1).jU, (J t hs.1).jL) : selT (stageFibreData A.P (t + 1)) 1) =
        (bpk (t + 1) hs).f 1 1 rfl (oneT1 (t + 1) (kx (hFull := hFull) hR)))
    (T : ∀ s (h : s ∈ goodSet A Pt), (bcCx (Rz s) (selCx
      (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData (placesTwoN C.K ℓ)
        ((Ecurve ℓ).baseChange C.K) hFull))).toCC ⟶
          (fibBlock (stP0 A s h)).toGCx.toCC)
    (hT : ∀ s h, T s h = GHom.toCC (bpk s h) ≫ GHom.toCC (fibSelRetract (stP0 A s h)).p)
    (s : ℕ) (h : s ∈ goodSet A Pt) (i : cD1 A.pre.m0 A.pre.m1 0) :
    PadicInt.toZModPow s ((stagesP0 A Pt hPt hadm hspl hpos J).jay s i) =
      ZInQ.Contrib.OneProof.Ms3StageInverse.rzEquivZMod s
        (degVec1 (T s h) (oneT1 s (kx (hFull := hFull) hR)) i) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by have := hpos s h.1; omega⟩
  rw [stagesP0_jay A Pt hPt hadm hspl hpos J h i, hT (t + 1) h]
  have e1 := jayOf_spec h.1 (J t h.1) (@Fintype.equivFin (cD1 A.pre.m0 A.pre.m1 0) _ i)
  rw [hJ t h] at e1
  simp only [Equiv.symm_apply_apply] at e1
  simp only [degVec1, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    fibSelRetract_p_f1]
  simp only [ghom_toCC_f1]
  rw [e1]
  exact (RingHom.congr_fun (rzEquivZMod_algebraMap (t + 1)) _).symm

include hPt hadm hspl hpos in
/-- **The slot-model data over the stage matrices `A.pre.mats`, at the base point `Pt`** (the cone
package on the `st0` lift `cP0`, retyped along its `d`-limits). PROVED. -/
theorem exists_chModelData {S₀ : ℕ → Set (HeightOneSpectrum (𝓞 C.K))}
    (hP : KummerPerfect (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) hFull)
    [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion C.K (placesTwoN C.K ℓ)
      ((Ecurve ℓ).baseChange C.K)]
    (h788 : NekovarProp788ii C.K) (hcm : IsTotallyComplex C.K) (hSfin : (placesTwoN C.K ℓ).Finite)
    (habove : ∀ v : HeightOneSpectrum (𝓞 C.K), 2 ∈ v.asIdeal → v ∈ placesTwoN C.K ℓ)
    (hS : ∀ s, placesTwoN C.K ℓ ⊆ S₀ s) (hS' : ∀ s, (S₀ s).Finite)
    (w wb : ∀ s, Places C.K (S₀ s)) (hw : ∀ s, (w s).1 ∉ placesTwoN C.K ℓ)
    (hwb : ∀ s, (wb s).1 ∉ placesTwoN C.K ℓ)
    (hpair : ∀ s (q : NewPlaces C.K (placesTwoN C.K ℓ) (S₀ s)), q.1 = (w s).1 ∨ q.1 = (wb s).1)
    (hne : ∀ s, (w s).1 ≠ (wb s).1) (Cc : ActualConj C.K (placesTwoN C.K ℓ)) (r : ℕ → ℕ)
    (hr : ∀ s, (r s).Prime) (hr2 : ∀ s, r s ≠ 2) (hfix : ∀ s, FrobQFixes C (r s))
    (hpl : ∀ s, SplitPair Cc.κ (r s) (w s).1 (wb s).1)
    (hT : ZInQ.Manuscript.RC.TateWiring.FrobeniusTrace (Ecurve ℓ))
    (hgood : ∀ s, ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) (r s)) {cE : ℕ}
    (hb : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (r s))
    (bB : ∀ s, s ∈ goodSet A Pt → ((selCx (movDpFull C.K (hS s) (Rz s)
      (LevMod C.K (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) s)
      (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull s))).toCC ⟶
        (selCx (fibData (stageSelData A.P s))).toCC))
    (hbB : ∀ s (h : s ∈ goodSet A Pt), QuasiIso (bB s h))
    (bpk : ∀ s (_ : s ∈ goodSet A Pt), GHom (bcCx (Rz s) (selCx
      (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerSelData (placesTwoN C.K ℓ)
        ((Ecurve ℓ).baseChange C.K) hFull))) (selCx (stageFibreData A.P s)))
    (hJ : ∀ t (hs : t + 1 ∈ goodSet A Pt),
      (((J t hs.1).jG, (J t hs.1).jU, (J t hs.1).jL) : selT (stageFibreData A.P (t + 1)) 1) =
        (bpk (t + 1) hs).f 1 1 rfl (oneT1 (t + 1) (kx (hFull := hFull) hR)))
    (hTb : ∀ s h, stageTFamP0 hS (stP0 A) bB s h =
      GHom.toCC (bpk s h) ≫ GHom.toCC (fibSelRetract (stP0 A s h)).p) :
    ∃ (κ : Fin (kummerModel hP).m0 ⊕ Unit ⊕ Fin (kummerModel hP).m1 → ℤ_[2])
      (_ : (kummerModel hP).d1 *ᵥ κ = 0) (b : (CK (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) hFull).X 0)
      (_ : ((CK (placesTwoN C.K ℓ) ((Ecurve ℓ).baseChange C.K) hFull).d 0 1).hom b =
        ((GHom.toCC (kummerModelHom hP)).f 1).hom κ - kx hR)
      (Dc : ConeHEquiv ℤ_[2] (Fin 2 ⊕ Fin 2) (kummerModel hP).d0 (kummerModel hP).d1 (kummerModel hP).d2
        (mlim U hU (fun s => ((A.pre.mats s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
        (mlim U hU (fun s => ((A.pre.mats s).d1.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)))
        (mlim U hU (fun s => ((A.pre.mats s).d2.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s))))
      (_ : LinearMap.ker (lin Dc.qd) = ⊥) (b₀ : Fin A.pre.m0 → ℤ_[2]),
      Limits.ulimVec U (stagesP0 A Pt hPt hadm hspl hpos J).jay = Dc.f1 *ᵥ κ + mlim U hU (fun s =>
        ((A.pre.mats s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)) *ᵥ b₀ := by
  obtain ⟨κ, hκ, bK, hbK⟩ := exists_kappa hP hR
  have hpos' : ∀ s ∈ goodSet A Pt, 0 < s := fun s h => hpos s h.1
  have hc : ∀ s (h : s ∈ goodSet A Pt), cP0 A Pt s =
      stageLift s (ZInQ.Contrib.OneProof.Ms7E9.st0Mat (stP0 A s h)) := cP0_spec A Pt
  obtain ⟨hd0, hd1, hd2⟩ := mlim_d_eq A Pt
  obtain ⟨b₀, hJ'⟩ := ulimVec_jay_eq hP U hU (cP0 A Pt) (goodSet_eventually A Pt hPt) (stP0 A)
    hc (stagePkgP0 hP hS hpos' (stP0 A) bB hbB h788 hcm hSfin habove hS' w wb hw hwb hpair hne
      h28 hI Cc r hr hr2 hfix hpl) (stageFamP0 hP hS (stP0 A) bB)
    (fun s h => (stagePkgP0_spec hP hS hpos' (stP0 A) bB hbB h788 hcm hSfin habove hS' w wb hw
      hwb hpair hne h28 hI Cc r hr hr2 hfix hpl s h).2)
    (stageTFamP0 hS (stP0 A) bB) (stageFamP0_factor hP hS (stP0 A) bB) hR κ bK hbK _
    (chainJay_toZModPow A hR hPt hadm hspl hpos J bpk hJ _ hTb)
  have hq := chainD_hq hP hS hpos' (stP0 A) bB hbB h788 hcm hSfin habove hS' w wb hw hwb hpair hne
    h28 hI Cc r hr hr2 hfix hpl U hU (cP0 A Pt) (goodSet_eventually A Pt hPt) hc hT hgood hb
  generalize noChainD U hU _ (cP0 A Pt) (goodSet_eventually A Pt hPt) (stP0 A) hc (stagePkgP0 hP hS hpos'
    (stP0 A) bB hbB h788 hcm hSfin habove hS' w wb hw hwb hpair hne h28 hI Cc r hr hr2 hfix hpl) =
    Dc at hq hJ'
  have hq' : LinearMap.ker (lin (ConeHEquiv.congrY hd0 hd1 hd2 Dc).qd) = ⊥ := by
    rw [ConeHEquiv.congrY_qd]; exact hq
  have hJ'' : Limits.ulimVec U (stagesP0 A Pt hPt hadm hspl hpos J).jay =
      (ConeHEquiv.congrY hd0 hd1 hd2 Dc).f1 *ᵥ κ + mlim U hU (fun s =>
        ((A.pre.mats s).d0.map PowerSeries.constantCoeff).map (PadicInt.toZModPow s)) *ᵥ b₀ := by
    rw [ConeHEquiv.congrY_f1]; exact hJ'.trans (congrArg (fun m => Dc.f1 *ᵥ κ + m *ᵥ b₀) hd0)
  exact ⟨κ, hκ, bK, hbK, _, hq', b₀, hJ''⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
