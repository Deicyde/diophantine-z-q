import ZInQKernel.Contrib.OneProof.R10Stages.ChainP0
import ZInQKernel.Contrib.OneProof.R10Stages.FibPhiP
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0Sw
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BPK

/-!
# Rank 10: the Kummer cycle of a point at the chain address `0` through a stage chain (BPK_P₀)

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-central-specialization` (tex 3895–3925, the
Kummer cycle `j_{t+1}(b₁)` of the point on the fibre cone of `C_∅`, tex 3912–3918), at the chain
address `0` of an address core `A` (presentation `P₀ = A.P`).

For any chain map `Φ` from the `2`-adic Kummer Selmer complex modulo `2^{t+1}` to the fibre of the
stage data of `P₀` whose global fibre cochain on `1 ⊗ x` is, pointwise, the point of the level-`(t+1)`
reduction of `x` at the inflated element (`hΦ`), the image of `1 ⊗ x` of a cocycle `x` whose
reduction is the Kummer cocycle of a division point `2^{t+1} Q = P` is a Kummer cycle of `P`
(`ChainP0.ChainJ`), with components those of the image on the nose.

* **`chainImage`** (abbreviation), **`chainImage_cycle`**, **`chainImage_cls`** (PROVED);
* **`chainJCycleOf`** (definition), **`chainJCycleOf_triple`** (PROVED, definitional).

At the stage chain `bpkChainP0` (the no-chain chain at the auxiliary presentation, the support change
to `P₀.S (t+1)` and `b′_{P₀}`), `hΦ` is the chain-stage fibre-cochain identity; this file is
generic in `Φ`. Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.R10Stages.ChainP0

open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.Ms4Final (AddrCore)
open ZInQ.Contrib.OneProof.Ms2Heegner
open ZInQ.Manuscript.RC.LambdaCoef (Lev projLev levTop continuousSMul_lev)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.OneProof.Ms3StageInverse (selCx_d_apply)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP (selFst oneT oneT_d oneT_zero ptMap_inclK')
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod)
open Classical

attribute [local instance] ptSAction levTop continuousSMul_lev

/-! The chain `fibPhi` (`ptLP`, `fibPhiP`, …) lives in `R10Stages.FibPhiP`. -/

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
  (A : AddrCore C D F 0 Ψ U hU h28 hI) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (t : ℕ)
  (Φ : GHom (bcCx (Rz (t + 1)) (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)))
    (selCx (stageFibreData A.P (t + 1))))

/-- The image of `1 ⊗ x` in degree one. Abbreviation. -/
abbrev chainImage (x : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X 1) :
    selT (stageFibreData A.P (t + 1)) 1 :=
  Φ.f 1 1 rfl (oneT hFull t x)

/-- **The image of a cocycle is a cycle.** PROVED. -/
theorem chainImage_cycle (x : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X 1)
    (hxd : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).d 1 2 rfl x = 0) :
    (selCx (stageFibreData A.P (t + 1))).d 1 2 rfl (chainImage A hFull t Φ x) = 0 := by
  refine (Φ.comm 1 2 1 2 rfl rfl rfl rfl (oneT hFull t x)).symm.trans ?_
  rw [oneT_d, hxd, oneT_zero, map_zero]

variable (hSP : S ⊆ A.P.S (t + 1))
  (hΦ : ∀ (x : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X 1)
    (g : GKS C.K (A.P.S (t + 1))),
    fibCochain1 A.P (t + 1) (selFst (chainImage A hFull t Φ x)) g =
      ptMap hSP ((Ecurve ℓ).baseChange C.K)
        ((projLev (t + 1) (cfun (n := 1) (selFst x) (fun _ => inflMap C.K hSP g)) :
          Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) : PtS C.K S ((Ecurve ℓ).baseChange C.K)))

include hΦ in
/-- **The global class of the image is the Kummer class of `P`**, when the level-`(t+1)` reduction
of `x` is the Kummer cocycle of a division point `2^{t+1} Q = P`. PROVED. -/
theorem chainImage_cls (hs : t + 1 ∈ A.Gs) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (x : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X 1)
    (Q : PtS C.K S ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) S Pt)
    (hx : ∀ g : GKS C.K S, ((projLev (t + 1) (cfun (n := 1) (selFst x) (fun _ => g)) :
      Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) : PtS C.K S ((Ecurve ℓ).baseChange C.K)) =
        g • Q - Q) :
    fibCls A.P (t + 1) (chainImage A hFull t Φ x).1 = fibKummer A.P t (A.I t hs) Pt := by
  have hcoch : fibCochain1 A.P (t + 1) (chainImage A hFull t Φ x).1 =
      cobHom (GKS C.K (A.P.S (t + 1))) (PtS C.K (A.P.S (t + 1)) ((Ecurve ℓ).baseChange C.K))
        (ptMap hSP ((Ecurve ℓ).baseChange C.K) Q) := by
    funext g
    refine (hΦ x g).trans ?_
    rw [hx, map_sub, ptMap_smul, cobHom_apply]
  have h2 : ((2 ^ (t + 1) : ℕ) : ℤ) • ptMap hSP ((Ecurve ℓ).baseChange C.K) Q =
      inclK ((Ecurve ℓ).baseChange C.K) (A.P.S (t + 1)) Pt := by
    rw [← map_zsmul, hQ, ptMap_inclK']
  change QuotientAddGroup.mk' _ (fibCochain1 A.P (t + 1) (chainImage A hFull t Φ x).1) = _
  rw [hcoch]
  exact (kummerMap_eq _ _ Pt _ h2).symm

/-- **The Kummer cycle of `P` through the stage chain `Φ`**: the components of the image of
`1 ⊗ x`, a cycle of the fibre cone of `C_∅` at `P₀` whose global class is the Kummer class of `P`.
Definition. -/
def chainJCycleOf (hs : t + 1 ∈ A.Gs) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (x : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X 1)
    (hxd : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).d 1 2 rfl x = 0)
    (Q : PtS C.K S ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) S Pt)
    (hx : ∀ g : GKS C.K S, ((projLev (t + 1) (cfun (n := 1) (selFst x) (fun _ => g)) :
      Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) : PtS C.K S ((Ecurve ℓ).baseChange C.K)) =
        g • Q - Q) :
    ChainJ A Pt t hs :=
  have hc := (selCx_d_apply (stageFibreData A.P (t + 1)) 1 2 rfl (chainImage A hFull t Φ x)).symm.trans
    (chainImage_cycle A hFull t Φ x hxd)
  { jG := (chainImage A hFull t Φ x).1
    jU := (chainImage A hFull t Φ x).2.1
    jL := (chainImage A hFull t Φ x).2.2
    hjG := congrArg Prod.fst hc
    hjU := congrArg (fun c => c.2.1) hc
    hj := sub_eq_zero.mp (congrArg (fun c => c.2.2) hc)
    hjcls := chainImage_cls A hFull t Φ hSP hΦ hs Pt x Q hQ hx }

/-- The components of `chainJCycleOf` are those of the image of `1 ⊗ x` (definitional). PROVED. -/
theorem chainJCycleOf_triple (hs : t + 1 ∈ A.Gs) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (x : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X 1)
    (hxd : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).d 1 2 rfl x = 0)
    (Q : PtS C.K S ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) S Pt)
    (hx : ∀ g : GKS C.K S, ((projLev (t + 1) (cfun (n := 1) (selFst x) (fun _ => g)) :
      Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) : PtS C.K S ((Ecurve ℓ).baseChange C.K)) =
        g • Q - Q) :
    (((chainJCycleOf A hFull t Φ hSP hΦ hs Pt x hxd Q hQ hx).jG,
      (chainJCycleOf A hFull t Φ hSP hΦ hs Pt x hxd Q hQ hx).jU,
      (chainJCycleOf A hFull t Φ hSP hΦ hs Pt x hxd Q hQ hx).jL) :
        selT (stageFibreData A.P (t + 1)) 1) =
      Φ.f 1 1 rfl ((1 : Rz (t + 1)) ⊗ₜ x) :=
  rfl

/-! ### The inner factors: the no-chain chain at the auxiliary presentation -/

section Inner

open ZInQ.Contrib.CloudB3RC53.SelmerDuality (supportMap)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (kummerCondsMod kummerRed supportSourceReduction)
open ZInQ.Contrib.OneProof.Ms7Mx.Shared (ghomComp)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F 0 G.toFamily)
  {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (t : ℕ)
  (hS : S ⊆ N.S₀ (t + 1))

/-- **The inner three factors** (reduction, support change `S ⊆ S₀`, D2's switch) at the auxiliary
no-chain presentation: literally the inner factors of the no-chain stage chain. Definition. -/
abbrev innerChain := ghomComp (ZInQ.Contrib.OneProof.Ms3StageInverseD2.dpSw C.K hS (Rz (t + 1))
    (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (t + 1))
    (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1)))
  (ghomComp (supportMap (galoisSupportData C.K hS (Rz (t + 1))
      (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) (urFactor C.K) (urFactor_spec C.K)
      (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1))))
    (supportSourceReduction ((Ecurve ℓ).baseChange C.K) hFull hS (t + 1)))

/-- **The global part of the inner image of `1 ⊗ x`, pointwise**: the reduction of `x` at the
inflation. PROVED. -/
theorem innerChain_fst_cfun
    (x : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X 1)
    (g : GKS C.K (N.S₀ (t + 1))) :
    cfun (n := 1) (selFst ((innerChain N hFull t hS).f 1 1 rfl (oneT hFull t x))) (fun _ => g) =
      kummerRed (t + 1) (cfun (n := 1) (selFst x) (fun _ => inflMap C.K hS g)) :=
  ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP.ssr_fst_cfun N hFull t hS x _

omit [(Ecurve ℓ).IsElliptic] in
/-- **The chain `fibPhi` of a reduction is the point of the level reduction.** PROVED. -/
theorem fibPhiP_kummerRed {S' : Set (HeightOneSpectrum (𝓞 C.K))} (hSS : S ⊆ S')
    (c : ZInQ.Manuscript.RC.LambdaCoef.TateS C.K S ((Ecurve ℓ).baseChange C.K)) :
    fibPhiP hSS t (kummerRed (t + 1) c) =
      ptMap hSS ((Ecurve ℓ).baseChange C.K)
        ((projLev (t + 1) c : Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) :
          PtS C.K S ((Ecurve ℓ).baseChange C.K)) := by
  have : Fact (1 < 2 ^ (t + 1)) := ⟨Nat.one_lt_two_pow (Nat.succ_ne_zero t)⟩
  rw [ZInQ.Contrib.OneProof.Ms3StageInverseD1.kummerRed_apply, fibPhiP_equiv, map_one, ZMod.val_one,
    one_smul]

end Inner

/-! ### The stage chain at `P₀` -/

section StageChain

open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (kummerCondsMod)
open ZInQ.Contrib.OneProof.Ms7Mx.Shared (ghomComp)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres)

attribute [local instance] ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.discreteTopology_Rz
  ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.injective_Rz

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} (P : StagedPresentation C D F 0 G.toFamily)
  (N : NoChainPres C D F 0 G.toFamily) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (t : ℕ)
  (hS : S ⊆ N.S₀ (t + 1)) (hS₀P : N.S₀ (t + 1) ⊆ P.S (t + 1))

/-- **The stage chain at `P₀`**: reduction, support change `S ⊆ S₀`, D2's switch (the no-chain
inner factors at the auxiliary presentation), the junction reindexing, the support change
`S₀ ⊆ P₀.S (t+1)`, and `b′_{P₀}`. Definition. -/
def bpkChainP0 (bprimeP0 : GHom (selCx (ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.MdMid hS hS₀P
      (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1)))) (selCx (stageFibreData P (t + 1)))) :
    GHom (bcCx (Rz (t + 1)) (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)))
      (selCx (stageFibreData P (t + 1))) :=
  ghomComp bprimeP0
    (ghomComp (ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.supportMapB hS hS₀P
        (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1)))
      (ghomComp (ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.mdSwIso hS hS₀P
          (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1)))
        (innerChain N hFull t hS)))

end StageChain

end ZInQ.Contrib.OneProof.R10Stages.ChainP0
