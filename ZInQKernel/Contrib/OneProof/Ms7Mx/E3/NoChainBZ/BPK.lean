import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BPAsm
import ZInQKernel.Contrib.OneProof.R10Stages.Stages

/-!
# Rank 10, no-chain `b′`: the Kummer cycle of a point through `b′`

Manuscript `diophantine_zq.tex`, display (4.5) in the fibre `t = 0` (tex 3895–3925, 3912–3916)
and (5.7c) (tex 5315–5342), at a no-chain presentation `N` of the address `0` (the empty family of
unused primes), stage `s = t + 1`, Kummer support `S = {v ∣ 2N}`.

For a cocycle `x` of the `2`-adic Kummer Selmer complex over `G_{K,S}` whose level-`s` reduction is
the Kummer cocycle `g ↦ g Q − Q` of a division point `2^s Q = P` (`hx`), the image of `1 ⊗ x` under
the stage chain `b′ ∘ σ′ ∘ (support change) ∘ (reduction)` is a cycle of the fibre cone of `C_∅`
whose global class is the Kummer class of `P`:

* **`bpkChain`** (definition): the stage chain, exported for the rank-10 `hkappa` relation;
  `oneT`, `selFst`, `bpkImage` (definitions);
* `ptMap_inclK'`, `gPt_ptMap`, `coe_tauS_eq`, `ptMap_refl` (PROVED): points along `S ⊆ S₀`;
* `fibPhi` (definition), `fibPhi_fibE0` (PROVED): the fibre of `T/2^s` read in `E(K_{S₀})`;
* `ncFibCochain1_eq_fibPhi`, `bpkImage_cycle`, `bpkImage_fst`, `bpkImage_cls` (PROVED);
* **`ncJCycleBP`** (definition), `ncJCycleBP_triple` (PROVED): an `NcJCycle` whose components are
  the image of `1 ⊗ x` under `bpkChain`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (Lev TateS projLev levTop continuousSMul_lev)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (supportMap)
open ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Contrib.OneProof.Ms2Heegner
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 Rz bcCx bcHom)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod kummerCondsMod kummerRed
  supportSourceReduction)
open ZInQ.Contrib.OneProof.Ms3StageInverse (selCx_d_apply)
open ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota (coefN coefN_tmul coefNInv coefN_coefNInv)
open ZInQ.Contrib.OneProof.Ms7Mx.Shared (ghomComp)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres famM0 NoChainE2Inputs)
open ZInQ.Contrib.OneProof.R10Stages (ncSelData ncFibreData ncFibCochain1 ncFibCochain1_tmul
  ncFibCls ncFibPt ncFibPt_smul ncFibKummer NcJCycle)
open scoped PowerSeries.WithPiTopology

attribute [local instance] levTop continuousSMul_lev fibAlg0

/-! ### Points along `S ⊆ S₀` -/

section Points

open scoped Classical

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K)

omit [NumberField K] in
/-- `E(K) → E(K_S) → E(K_{S₀})` is `E(K) → E(K_{S₀})`. PROVED. -/
theorem ptMap_inclK' (h : S ⊆ S₀) (P : W.toAffine.Point) :
    ptMap h W (inclK W S P) = inclK W S₀ P := by
  change WeierstrassCurve.Affine.Point.map (W' := W.toAffine) (ksIncl h)
      (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) (Algebra.ofId K (KS K S)) P) =
    WeierstrassCurve.Affine.Point.map (W' := W.toAffine) (Algebra.ofId K (KS K S₀)) P
  have e1 := WeierstrassCurve.Affine.Point.map_map (W' := W.toAffine)
    (Algebra.ofId K (KS K S)) (ksIncl h) P
  have e3 : (ksIncl h).comp (Algebra.ofId K (KS K S)) = Algebra.ofId K (KS K S₀) :=
    AlgHom.ext fun a => by
      rw [AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.commutes, Algebra.ofId_apply]
  exact e1.trans (congrArg (fun f => WeierstrassCurve.Affine.Point.map
    (W' := W.toAffine) f P) e3)

omit [NumberField K] in
theorem val_inclusion' {E F : IntermediateField K (AlgebraicClosure K)} (hEF : E ≤ F) (x : E) :
    F.val (IntermediateField.inclusion hEF x) = E.val x :=
  IntermediateField.coe_inclusion hEF x

omit [NumberField K] in
/-- The two embeddings into `K̄` agree along `S ⊆ S₀`. PROVED. -/
theorem inclS_ksIncl (h : S ⊆ S₀) (x : KS K S) : inclS K S₀ (ksIncl h x) = inclS K S x := by
  unfold inclS ksIncl
  exact val_inclusion' _ x

omit [NumberField K] in
/-- The comparison into `E(K̄)` is compatible with `S ⊆ S₀`. PROVED. -/
theorem gPt_ptMap (h : S ⊆ S₀) (P : PtS K S W) :
    ZInQ.Contrib.OneProof.Ms7Mx.E4.gPt (S := S₀) W (ptMap h W P) =
      ZInQ.Contrib.OneProof.Ms7Mx.E4.gPt (S := S) W P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (congrArg _ (map_zero (ptMap h W))).trans ((map_zero _).trans (map_zero _).symm)
  · change ZInQ.Contrib.OneProof.Ms7Mx.E4.gPt W (WeierstrassCurve.Affine.Point.map (ksIncl h)
      (WeierstrassCurve.Affine.Point.some x y hxy)) = _
    rw [WeierstrassCurve.Affine.Point.map_some, ZInQ.Contrib.OneProof.Ms7Mx.E4.gPt_some,
      ZInQ.Contrib.OneProof.Ms7Mx.E4.gPt_some]
    exact congrArg (ptEquiv K W) ((WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr
      ⟨inclS_ksIncl h x, inclS_ksIncl h y⟩)

variable [W.IsElliptic] (n : ℕ) [NeZero n]

/-- **`tauS` is the map of points along `S ⊆ S₀`.** PROVED. -/
theorem coe_tauS_eq (h : S ⊆ S₀) (hW : FullTorsion K S W n) (hW₀ : FullTorsion K S₀ W n)
    (l : TorsS K S W n) :
    ((ZInQ.Contrib.OneProof.Ms7Mx.E4.tauS W n hW hW₀ l : TorsS K S₀ W n) : PtS K S₀ W) =
      ptMap h W (l : PtS K S W) := by
  apply ZInQ.Contrib.OneProof.Ms7Mx.E4.gPt_injective (S := S₀) W
  rw [gPt_ptMap, ← ZInQ.Contrib.OneProof.Ms7Mx.E4.coe_gTors,
    ← ZInQ.Contrib.OneProof.Ms7Mx.E4.coe_gTors, ← ZInQ.Contrib.OneProof.Ms7Mx.E4.gTorsEquiv_apply W n hW₀,
    ← ZInQ.Contrib.OneProof.Ms7Mx.E4.gTorsEquiv_apply W n hW]
  exact congrArg Subtype.val (AddEquiv.apply_symm_apply _ _)

omit [NumberField K] [W.IsElliptic] [NeZero n] in
/-- `E(K_{S₀}) → E(K_{S₀})` along `S₀ ⊆ S₀` is the identity. PROVED. -/
theorem ptMap_refl (P : PtS K S₀ W) : ptMap (Set.Subset.refl S₀) W P = P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact map_zero _
  · change WeierstrassCurve.Affine.Point.map (ksIncl (Set.Subset.refl S₀))
      (WeierstrassCurve.Affine.Point.some x y hxy) = _
    rw [WeierstrassCurve.Affine.Point.map_some]
    have e : ∀ z : KS K S₀, ksIncl (Set.Subset.refl S₀) z = z := fun z => by
      unfold ksIncl
      exact Subtype.ext (IntermediateField.coe_inclusion _ z)
    exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨e x, e y⟩

end Points

/-! ### The fibre of `T/2^s` read in `E(K_{S₀})` -/

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F 0 G.toFamily)
  {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (t : ℕ)
  (hS : S ⊆ N.S₀ (t + 1))

omit [(Ecurve ℓ).IsElliptic] in
theorem ptMap_lev_kill (l : Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) :
    (2 ^ (t + 1) : ℕ) • (ptMap hS ((Ecurve ℓ).baseChange C.K)
      (l : PtS C.K S ((Ecurve ℓ).baseChange C.K)) : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K)) =
      0 := by
  rw [← map_nsmul]
  have h := congrArg Subtype.val (tors_kill (S₀ := S) ((Ecurve ℓ).baseChange C.K) (t + 1) l)
  rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h
  rw [h, map_zero]

/-- A point of `E(K_S)[2^s]` read in `E(K_{S₀})`. Definition. -/
abbrev ptL (l : Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) :
    PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) :=
  ptMap hS ((Ecurve ℓ).baseChange C.K) (l : PtS C.K S ((Ecurve ℓ).baseChange C.K))

omit [(Ecurve ℓ).IsElliptic] in
theorem ptL_kill (l : Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) :
    2 ^ (t + 1) • ptL N t hS l = 0 :=
  ptMap_lev_kill N t hS l

omit [(Ecurve ℓ).IsElliptic] in
theorem ptL_add (l l' : Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) :
    ptL N t hS (l + l') = ptL N t hS l + ptL N t hS l' := by
  unfold ptL
  rw [AddSubgroup.coe_add, map_add]

omit [(Ecurve ℓ).IsElliptic] in
theorem ptL_zsmul (r : ℤ) (l : Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) :
    ptL N t hS (r • l) = r • ptL N t hS l := by
  unfold ptL
  rw [AddSubgroup.coe_zsmul, map_zsmul]

/-- The bilinear form `(b, l) ↦ b · l` with values in `E(K_{S₀})`. Definition. -/
def fibPhiBil : Rz (t + 1) →+ Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1) →+
    PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) :=
  AddMonoidHom.mk' (fun b => AddMonoidHom.mk'
      (fun l => (nu (t + 1) b).val • ptL N t hS l)
      (fun l l' => (congrArg (fun P => (nu (t + 1) b).val • P) (ptL_add N t hS l l')).trans
        (nsmul_add _ _ _)))
    (fun b b' => AddMonoidHom.ext fun l =>
      (congrArg (fun a : ZMod (2 ^ (t + 1)) => a.val • ptL N t hS l)
        (map_add (nu (t + 1)) b b')).trans ((vsmul (t + 1) _ (ptL_kill N t hS l)).map_add _ _))

omit [(Ecurve ℓ).IsElliptic] in
theorem fibPhiBil_apply (b : Rz (t + 1)) (l : Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) :
    fibPhiBil N t hS b l = (nu (t + 1) b).val • ptL N t hS l :=
  rfl

/-- **`T/2^s` read in `E(K_{S₀})`**: `b ⊗ l ↦ b · l`. Definition. -/
def fibPhi : LevMod C.K S ((Ecurve ℓ).baseChange C.K) (t + 1) →+
    PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K) :=
  (TensorProduct.liftAddHom (fibPhiBil N t hS) (fun r b l => by
      have e1 : (nu (t + 1) (r • b)).val • ptL N t hS l = r • ((nu (t + 1) b).val • ptL N t hS l) :=
        (congrArg (fun a : ZMod (2 ^ (t + 1)) => a.val • ptL N t hS l)
          (map_zsmul (nu (t + 1)) r b)).trans ((vsmul (t + 1) _ (ptL_kill N t hS l)).map_zsmul _ _)
      rw [fibPhiBil_apply, fibPhiBil_apply, e1, ptL_zsmul, smul_comm])).comp
    (CoefMod.equiv (Rz (t + 1)) 1 (Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1))).symm.toAddMonoidHom

omit [(Ecurve ℓ).IsElliptic] in
theorem fibPhi_equiv (b : Rz (t + 1)) (l : Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) :
    fibPhi N t hS (CoefMod.equiv (Rz (t + 1)) 1 _ (b ⊗ₜ[ℤ] l)) =
      (nu (t + 1) b).val • ptL N t hS l := by
  unfold fibPhi
  rw [AddMonoidHom.comp_apply]
  erw [LinearEquiv.symm_apply_apply, TensorProduct.liftAddHom_tmul]
  rfl

omit [(Ecurve ℓ).IsElliptic] in
theorem fibPhi_smul (b : Rz (t + 1)) (w : LevMod C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) :
    fibPhi N t hS (b • w) = (nu (t + 1) b).val • fibPhi N t hS w := by
  obtain ⟨z, rfl⟩ := (CoefMod.equiv (Rz (t + 1)) 1
    (Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1))).surjective w
  induction z using TensorProduct.inductionOn with
  | tmul b' l =>
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, fibPhi_equiv, fibPhi_equiv, map_mul,
      val_mul_nsmul (t + 1) (ptMap_lev_kill N t hS l)]
  | add z z' hz hz' =>
    rw [map_add, smul_add, map_add (fibPhi N t hS), map_add (fibPhi N t hS), hz, hz', smul_add]

/-- **The fibre identification read in `E(K_{S₀})` is the fibre map of `M_s`.** PROVED. -/
theorem fibPhi_fibE0 (m : famM0 N (t + 1) (t + 1)) :
    fibPhi N t hS (fibE0 N hFull t hS (1 ⊗ₜ m)) = ncFibPt N (t + 1) m := by
  obtain ⟨z, rfl⟩ := (stageTensorEquiv0 N hFull (t + 1)).surjective m
  induction z using TensorProduct.inductionOn with
  | tmul a l =>
    have e1 : fibE0 N hFull t hS (1 ⊗ₜ stageTensorEquiv0 N hFull (t + 1) (a ⊗ₜ[ℤ] l)) =
        CoefMod.equiv (Rz (t + 1)) 1 _ ((1 * fib0 (t + 1) a) ⊗ₜ[ℤ] l) :=
      ZInQ.Contrib.OneProof.Ms3StageInverse.D3G.fibreLevEquivG_tmul (t + 1)
        (stageTensorEquiv0 N hFull (t + 1)) 1 a l
    have e2 : a ⊗ₜ[ℤ] l = a • ((1 : StageRing (t + 1)) ⊗ₜ[ℤ] l) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have e3 : ncFibPt N (t + 1) (stageTensorEquiv0 N hFull (t + 1) ((1 : StageRing (t + 1)) ⊗ₜ[ℤ] l)) =
        ptMap hS ((Ecurve ℓ).baseChange C.K) (l : PtS C.K S ((Ecurve ℓ).baseChange C.K)) := by
      change torsInclS (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K) (t + 1)
          (fibT ((Ecurve ℓ).baseChange C.K) (t + 1) (N.alphaF (t + 1) (t + 1))
            (famMk0 N (t + 1) (ZInQ.Manuscript.RC.Limits.stageEquiv (t + 1) 1 ⊗ₜ[ℤ]
              stageTors0 N hFull (t + 1) l))) = _
      rw [map_one]
      change torsInclS (Set.Subset.refl (N.S₀ (t + 1))) ((Ecurve ℓ).baseChange C.K) (t + 1)
          (fibT ((Ecurve ℓ).baseChange C.K) (t + 1) (N.alphaF (t + 1) (t + 1))
            (ZInQ.Manuscript.RC.KummerMaps.oneTmul _ (N.alphaF (t + 1) (t + 1)) _
              (stageTors0 N hFull (t + 1) l))) = _
      rw [fibT_oneTmul, torsInclS_apply, ptMap_refl]
      exact coe_tauS_eq _ (2 ^ (t + 1)) hS (hFull (t + 1)) ((N.full (t + 1)).full (t + 1)) l
    rw [e1, fibPhi_equiv, one_mul, nu_fib0, e2, map_smul, ncFibPt_smul, e3]
  | add z z' hz hz' =>
    rw [map_add, TensorProduct.tmul_add, map_add, map_add, ← hz, ← hz']
    exact map_add (fibPhi N t hS) _ _

variable [∀ s, DecidableEq (Places C.K (N.S₀ s))]

/-- **The fibre class cochain through the coefficient identification**: `ncFibCochain1 z (g)` is
`fibPhi` of the value at `g` of `coefN z`. PROVED. -/
theorem ncFibCochain1_eq_fibPhi
    (z : (bcCx (Rz (t + 1)) (natCx (contCochains (StageRing (t + 1)) (GKS C.K (N.S₀ (t + 1)))
      (famM0 N (t + 1) (t + 1))))).X 1) (g : GKS C.K (N.S₀ (t + 1))) :
    ncFibCochain1 N (t + 1) z g = fibPhi N t hS (cfun (k := Rz (t + 1))
      (G := GKS C.K (N.S₀ (t + 1))) (M := LevI0 N t hS) (n := 1)
      ((coefN (Rz (t + 1)) (fibE0 N hFull t hS) (fibE0_smul N hFull t hS)).f 1 1 rfl z)
      (fun _ => g)) := by
  induction z using TensorProduct.inductionOn with
  | tmul b c =>
    erw [ncFibCochain1_tmul, coefN_tmul]
    change _ = fibPhi N t hS (b • fibE0 N hFull t hS (1 ⊗ₜ cfun c (fun _ => g)))
    exact ((fibPhi_smul N t hS b _).trans
      (congrArg (fun P => (nu (t + 1) b).val • P) (fibPhi_fibE0 N hFull t hS _))).symm
  | add z z' hz hz' =>
    erw [map_add, Pi.add_apply, hz, hz', map_add]
    exact (map_add (fibPhi N t hS) _ _).symm

end Stage

/-! ### The Kummer cycle through `b′` -/

section Cycle

open scoped Classical

attribute [local instance] ptSAction

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F 0 G.toFamily)
  [∀ s, DecidableEq (Places C.K (N.S₀ s))] {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (t : ℕ)
  (hS : S ⊆ N.S₀ (t + 1)) (hPk : placesTwoN C.K ℓ ⊆ S) [Fintype (Places C.K (N.S₀ (t + 1)))]

/-- `y ↦ 1 ⊗ y` into the base change along `ℤ₂ → ℤ/2^s`. Definition. -/
def oneT {n : ℤ} (y : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X n) :
    (bcCx (Rz (t + 1)) (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull))).X n :=
  (1 : Rz (t + 1)) ⊗ₜ y

theorem oneT_d (y : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X 1) :
    (bcCx (Rz (t + 1)) (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull))).d 1 2 rfl
      (oneT hFull t y) =
    oneT hFull t ((selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).d 1 2 rfl y) :=
  rfl

theorem oneT_zero {n : ℤ} :
    oneT hFull t (0 : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X n) = 0 :=
  TensorProduct.tmul_zero _ _

omit [(Ecurve ℓ).IsElliptic] in
/-- The global component of a cochain of a Selmer complex. Definition. -/
def selFst {k : Type} [CommRing k] {Dd : SelData k} {n : ℤ} (c : (selCx Dd).X n) : Dd.G.X n :=
  (show selT Dd n from c).1

/-- **The stage chain** `b′ ∘ σ′ ∘ (support change) ∘ (reduction)` from the `2`-adic Kummer
Selmer complex modulo `2^s` to the fibre of the no-chain stage data. Definition. -/
def bpkChain : GHom (bcCx (Rz (t + 1))
      (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)))
    (selCx (StD0 N t)) :=
  ghomComp (noChainBPrime N hFull t hS hPk)
    (ghomComp (ZInQ.Contrib.OneProof.Ms3StageInverseD2.dpSw C.K hS (Rz (t + 1))
        (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (t + 1))
        (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1)))
      (ghomComp (supportMap (galoisSupportData C.K hS (Rz (t + 1))
          (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) (urFactor C.K) (urFactor_spec C.K)
          (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1))))
        (supportSourceReduction ((Ecurve ℓ).baseChange C.K) hFull hS (t + 1))))

/-- The image of `1 ⊗ x` in degree one. Definition. -/
abbrev bpkImage (x : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X 1) :
    selT (StD0 N t) 1 :=
  (bpkChain N hFull t hS hPk).f 1 1 rfl (oneT hFull t x)

omit [∀ s, DecidableEq (Places C.K (N.S₀ s))] in
/-- The global part of the image (definitional). PROVED. -/
theorem bpkImage_fst_eq (x : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X 1) :
    (bpkImage N hFull t hS hPk x).1 = (bG0 N hFull t hS).f 1 1 rfl
      (selFst ((supportMap (galoisSupportData C.K hS (Rz (t + 1))
          (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) (urFactor C.K) (urFactor_spec C.K)
          (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1)))).f 1 1 rfl
        ((supportSourceReduction ((Ecurve ℓ).baseChange C.K) hFull hS (t + 1)).f 1 1 rfl
          (oneT hFull t x)))) :=
  rfl

omit [∀ s, DecidableEq (Places C.K (N.S₀ s))] in
/-- **The image of a cocycle is a cycle.** PROVED. -/
theorem bpkImage_cycle (x : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X 1)
    (hxd : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).d 1 2 rfl x = 0) :
    (selCx (StD0 N t)).d 1 2 rfl (bpkImage N hFull t hS hPk x) = 0 := by
  refine ((bpkChain N hFull t hS hPk).comm 1 2 1 2 rfl rfl rfl rfl (oneT hFull t x)).symm.trans ?_
  rw [oneT_d, hxd, oneT_zero, map_zero]

omit [∀ s, DecidableEq (Places C.K (N.S₀ s))] [Fintype (Places C.K (N.S₀ (t + 1)))] in
/-- The global part of the reduction of `1 ⊗ x` is the reduction of the global part, pointwise.
PROVED. -/
theorem ssr_fst_cfun (x : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X 1)
    (h : Fin 1 → GKS C.K S) :
    cfun (n := 1) (selFst ((supportSourceReduction ((Ecurve ℓ).baseChange C.K) hFull hS (t + 1)).f
      1 1 rfl (oneT hFull t x))) h = kummerRed (t + 1) (cfun (n := 1) (selFst x) h) := by
  have h2 := congrArg Prod.fst (ZInQ.Contrib.OneProof.Ms3StageInverseD1.selRedGHom_tmul (Rz (t + 1))
    (GS := GKS C.K S) (Gv := fun v : Places C.K S => Gloc C.K v.1)
    (loc := fun v => locMap C.K S v.1) (T := TateS C.K S ((Ecurve ℓ).baseChange C.K))
    (N := LevMod C.K S ((Ecurve ℓ).baseChange C.K) (t + 1))
    (kummerRed (t + 1)) (ZInQ.Contrib.OneProof.Ms3StageInverseD1.continuous_kummerRed (t + 1))
    (ZInQ.Contrib.OneProof.Ms3StageInverseD1.kummerRed_galois (t + 1))
    (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerLocalConditions S
      ((Ecurve ℓ).baseChange C.K) hFull) 1 1 (show selT (selData ℤ_[2] (GKS C.K S)
        (fun v : Places C.K S => Gloc C.K v.1) (fun v => locMap C.K S v.1)
        (TateS C.K S ((Ecurve ℓ).baseChange C.K))
        (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerLocalConditions S
          ((Ecurve ℓ).baseChange C.K) hFull)) 1 from x))
  have h3 := ZInQ.Contrib.OneProof.Ms3StageInverseD1.coefGHom_tmul (Rz (t + 1))
    (ZInQ.Contrib.OneProof.Ms3StageInverseD1.globalRed (Rz (t + 1)) (kummerRed (t + 1))
      (ZInQ.Contrib.OneProof.Ms3StageInverseD1.continuous_kummerRed (t + 1))
      (ZInQ.Contrib.OneProof.Ms3StageInverseD1.kummerRed_galois (t + 1))) 1 1 (selFst x)
  rw [one_smul] at h3
  exact (congrArg (fun c => cfun (n := 1) c h) (h2.trans h3)).trans
    (ZInQ.Contrib.OneProof.Ms3StageInverseD1.cfun_globalRed (Rz (t + 1)) _ _ _ 1 (selFst x) h)

omit [∀ s, DecidableEq (Places C.K (N.S₀ s))] [Fintype (Places C.K (N.S₀ (t + 1)))] in
/-- The global part of the support change is the inflation, pointwise. PROVED. -/
theorem supportMap_fst_cfun (y : (selCx (galoisSupportData C.K hS (Rz (t + 1))
      (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) (urFactor C.K) (urFactor_spec C.K)
      (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1))).D).X 1)
    (g : GKS C.K (N.S₀ (t + 1))) :
    cfun (n := 1) (selFst ((supportMap (galoisSupportData C.K hS (Rz (t + 1))
        (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) (urFactor C.K) (urFactor_spec C.K)
        (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1)))).f 1 1 rfl y))
      (fun _ => g) = cfun (n := 1) (selFst y) (fun _ => inflMap C.K hS g) :=
  rfl

omit [∀ s, DecidableEq (Places C.K (N.S₀ s))] in
/-- **The global part of the image, pointwise**: the coefficient identification of the global
part at `g` is the reduction of `x` at the inflation of `g`. PROVED. -/
theorem bpkImage_fst (x : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X 1)
    (g : GKS C.K (N.S₀ (t + 1))) :
    cfun (k := Rz (t + 1)) (G := GKS C.K (N.S₀ (t + 1))) (M := LevI0 N t hS) (n := 1)
        ((coefN (Rz (t + 1)) (fibE0 N hFull t hS) (fibE0_smul N hFull t hS)).f 1 1 rfl
          (bpkImage N hFull t hS hPk x).1) (fun _ => g) =
      kummerRed (t + 1) (cfun (n := 1) (selFst x) (fun _ => inflMap C.K hS g)) := by
  have h1 := coefN_coefNInv (Rz (t + 1)) (fibE0 N hFull t hS) (fibE0_smul N hFull t hS) 1
    (selFst ((supportMap (galoisSupportData C.K hS (Rz (t + 1))
          (LevMod C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) (urFactor C.K) (urFactor_spec C.K)
          (kummerCondsMod ((Ecurve ℓ).baseChange C.K) hFull (t + 1)))).f 1 1 rfl
        ((supportSourceReduction ((Ecurve ℓ).baseChange C.K) hFull hS (t + 1)).f 1 1 rfl
          (oneT hFull t x))))
  rw [bpkImage_fst_eq, h1]
  exact (supportMap_fst_cfun N hFull t hS _ g).trans (ssr_fst_cfun N hFull t hS x _)

/-- **The global class of the image is the Kummer class of `P`**, when the level-`s` reduction of
`x` is the Kummer cocycle of a division point `2^s Q = P`. PROVED. -/
theorem bpkImage_cls (I : NoChainE2Inputs N t) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (x : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X 1)
    (Q : PtS C.K S ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) S Pt)
    (hx : ∀ g : GKS C.K S, ((projLev (t + 1) (cfun (n := 1) (selFst x) (fun _ => g)) :
      Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) : PtS C.K S ((Ecurve ℓ).baseChange C.K)) =
        g • Q - Q) :
    ncFibCls N (t + 1) (bpkImage N hFull t hS hPk x).1 = ncFibKummer I Pt := by
  have : Fact (1 < 2 ^ (t + 1)) := ⟨Nat.one_lt_two_pow (Nat.succ_ne_zero t)⟩
  have hcoch : ncFibCochain1 N (t + 1) (bpkImage N hFull t hS hPk x).1 =
      cobHom (GKS C.K (N.S₀ (t + 1))) (PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
        (ptMap hS ((Ecurve ℓ).baseChange C.K) Q) := by
    funext g
    refine (ncFibCochain1_eq_fibPhi N hFull t hS _ g).trans ?_
    rw [bpkImage_fst,
      ZInQ.Contrib.OneProof.Ms3StageInverseD1.kummerRed_apply, fibPhi_equiv, map_one, ZMod.val_one,
      one_smul, ptL, hx, map_sub, ptMap_smul, cobHom_apply]
  have h2 : ((2 ^ (t + 1) : ℕ) : ℤ) • ptMap hS ((Ecurve ℓ).baseChange C.K) Q =
      inclK ((Ecurve ℓ).baseChange C.K) (N.S₀ (t + 1)) Pt := by
    rw [← map_zsmul, hQ, ptMap_inclK']
  change QuotientAddGroup.mk' _ (ncFibCochain1 N (t + 1) (bpkImage N hFull t hS hPk x).1) = _
  rw [hcoch]
  exact (kummerMap_eq _ _ Pt _ h2).symm

/-- **The Kummer cycle of `P` through `b′`**: the components of the image of `1 ⊗ x`, a cycle of
the fibre cone of `C_∅` whose global class is the Kummer class of `P`. Definition. -/
def ncJCycleBP (I : NoChainE2Inputs N t) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (x : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X 1)
    (hxd : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).d 1 2 rfl x = 0)
    (Q : PtS C.K S ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) S Pt)
    (hx : ∀ g : GKS C.K S, ((projLev (t + 1) (cfun (n := 1) (selFst x) (fun _ => g)) :
      Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) : PtS C.K S ((Ecurve ℓ).baseChange C.K)) =
        g • Q - Q) :
    NcJCycle I Pt :=
  have hc := (selCx_d_apply (StD0 N t) 1 2 rfl (bpkImage N hFull t hS hPk x)).symm.trans
    (bpkImage_cycle N hFull t hS hPk x hxd)
  { jG := (bpkImage N hFull t hS hPk x).1
    jU := (bpkImage N hFull t hS hPk x).2.1
    jL := (bpkImage N hFull t hS hPk x).2.2
    hjG := congrArg Prod.fst hc
    hjU := congrArg (fun c => c.2.1) hc
    hj := sub_eq_zero.mp (congrArg (fun c => c.2.2) hc)
    hjcls := bpkImage_cls N hFull t hS hPk I Pt x Q hQ hx }

/-- The components of `ncJCycleBP` are those of the image of `1 ⊗ x` (definitional). PROVED. -/
theorem ncJCycleBP_triple (I : NoChainE2Inputs N t) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point)
    (x : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).X 1)
    (hxd : (selCx (tateKummerSelData S ((Ecurve ℓ).baseChange C.K) hFull)).d 1 2 rfl x = 0)
    (Q : PtS C.K S ((Ecurve ℓ).baseChange C.K))
    (hQ : ((2 ^ (t + 1) : ℕ) : ℤ) • Q = inclK ((Ecurve ℓ).baseChange C.K) S Pt)
    (hx : ∀ g : GKS C.K S, ((projLev (t + 1) (cfun (n := 1) (selFst x) (fun _ => g)) :
      Lev C.K S ((Ecurve ℓ).baseChange C.K) (t + 1)) : PtS C.K S ((Ecurve ℓ).baseChange C.K)) =
        g • Q - Q) :
    (((ncJCycleBP N hFull t hS hPk I Pt x hxd Q hQ hx).jG,
      (ncJCycleBP N hFull t hS hPk I Pt x hxd Q hQ hx).jU,
      (ncJCycleBP N hFull t hS hPk I Pt x hxd Q hQ hx).jL) : (selCx (StD0 N t)).X 1) =
      (bpkChain N hFull t hS hPk).f 1 1 rfl ((1 : Rz (t + 1)) ⊗ₜ x) :=
  rfl

end Cycle

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP
