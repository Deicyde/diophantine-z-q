import ZInQKernel.Contrib.OneProof.R10Stages.ChainJBP

/-! # Rank 10 (BPK_P₀): `bpkChainP0_hΦ` (PROVED, the fibre-cochain identity at `bpkChainP0` from
`hbG`), `chainJCycleBP` (definition), `chainJCycleBP_triple` (PROVED, definitional). -/

noncomputable section

namespace ZInQ.Contrib.OneProof.R10Stages.ChainP0

open TensorProduct NumberField IsDedekindDomain ZInQ.Contrib.OneProof.Ms2Heegner Classical
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.Ms4Final (AddrCore)
open ZInQ.Manuscript.RC.LambdaCoef (Lev projLev levTop continuousSMul_lev)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP (selFst)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod kummerCondsMod)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres)

attribute [local instance] ptSAction levTop continuousSMul_lev
  ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.discreteTopology_Rz

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : Limits.MilneADT_I_2_8}
  {hI : Local.IwasawaGenerators} (A : AddrCore C D F 0 G U hU h28 hI)
  (N : NoChainPres C D F 0 G.toFamily) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (t : ℕ)
  (hS : S ⊆ N.S₀ (t + 1)) (hS₀P : N.S₀ (t + 1) ⊆ A.P.S (t + 1))
  (bprimeP0 : GHom (selCx (ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.MdMid hS hS₀P
    (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1)))) (selCx (stageFibreData A.P (t + 1))))
  (hbG : ∀ (z : (selCx (ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.MdMid hS hS₀P
      (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1)))).X 1) (g : GKS C.K (A.P.S (t + 1))),
    fibCochain1 A.P (t + 1) (selFst (bprimeP0.f 1 1 rfl z)) g = fibPhiP (hS.trans hS₀P) t
      (@id (InflMod hS₀P (InflMod hS (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (t + 1))))
        (cfun (n := 1) (selFst z) (fun _ => g))))

include hbG in
/-- **The fibre-cochain identity at the stage chain `bpkChainP0`.** PROVED. -/
theorem bpkChainP0_hΦ (x : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X 1)
    (g : GKS C.K (A.P.S (t + 1))) :
    fibCochain1 A.P (t + 1) (selFst (chainImage A hFull t (bpkChainP0 A.P N hFull t hS hS₀P bprimeP0) x)) g =
      ptMap (hS.trans hS₀P) ((Ecurve ℓ).baseChange C.K)
        ((projLev (t + 1) (cfun (n := 1) (selFst x) (fun _ => inflMap C.K (hS.trans hS₀P) g)) :
          Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) : PtS C.K S ((Ecurve ℓ).baseChange C.K)) := by
  refine (hbG _ g).trans ?_
  erw [ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0.supportMapB_fst_cfun,
    innerChain_fst_cfun N hFull t hS x (inflMap C.K hS₀P g), fibPhiP_kummerRed]
  rw [inflMap_trans hS hS₀P g]

/-- **The Kummer cycle of `P` through `bpkChainP0`** (`chainJCycleBP hs Pt x hxd Q hQ hx`). -/
abbrev chainJCycleBP (hs : t + 1 ∈ A.Gs) := chainJCycleOf A hFull t
  (bpkChainP0 A.P N hFull t hS hS₀P bprimeP0) (hS.trans hS₀P) (bpkChainP0_hΦ A N hFull t hS hS₀P bprimeP0 hbG) hs

/-- Its components are those of `bpkChainP0 (1 ⊗ x)` (definitional). PROVED. -/
theorem chainJCycleBP_triple (hs : t + 1 ∈ A.Gs) : ∀ Pt x hxd Q hQ hx,
    (((chainJCycleBP A N hFull t hS hS₀P bprimeP0 hbG hs Pt x hxd Q hQ hx).jG,
      (chainJCycleBP A N hFull t hS hS₀P bprimeP0 hbG hs Pt x hxd Q hQ hx).jU,
      (chainJCycleBP A N hFull t hS hS₀P bprimeP0 hbG hs Pt x hxd Q hQ hx).jL) :
        selT (stageFibreData A.P (t + 1)) 1) =
      (bpkChainP0 A.P N hFull t hS hS₀P bprimeP0).f 1 1 rfl ((1 : Rz (t + 1)) ⊗ₜ x) :=
  fun _ _ _ _ _ _ => rfl

end ZInQ.Contrib.OneProof.R10Stages.ChainP0
