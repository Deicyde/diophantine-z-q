import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.AugMatch
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.StageSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClearV

/-!
# (R3 · step 3, item 5) The L.A match at the stage blocks of the base address

Manuscript `diophantine_zq.tex`, Lemma 9.7 (tex 5394–5426, 5455–5463). At the base address
`x = 0` the leaf's Frobenius value is `z = 1 + t` (the sign `x(ε(F̃r_q))` is trivial), so the stage
disk block of the chain-built model is `(1 + t)^{±1} • Fr − q` at the stage, the sign `+` on the
first side of each step. The first side is the orientation (`pos_iff_side`, from `xiFrob` and the
genuine character's `orient_one` / `orientBar_neg`), so the limit of the stage disk blocks is the
limit family block of `AugMatch`, and the per-place basis change `W_v` conjugates it into `A_v`:

* `pos_iff_side` (PROVED): `ms3_pos v = !(σ v).2`;
* `stageDiskBlk_lim` (PROVED): the scalar limit of the stage disk blocks at `x = 0`;
* **`placeBasis_hA_stage'`** (PROVED, over `ms3Blocks`) and **`placeBasis_hA_stage`** (PROVED,
  over `ms6BlocksAtV`): the per-place `L.A` match at the scalar limit.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

namespace I5

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap NewPlaces Places)
open ZInQ.Manuscript.RC.Determinant (Lam)
open ZInQ.Manuscript.RC.Limits (stageMap)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.OneProof.ClearingLeaf (uLam)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC.CoefModules (newPlace)
open ZInQ.Contrib.OneProof.Ms3Clearing (ms3_below ms3_pos ms3_φ ms3_hφ ms3_hpos ms3Blocks)
open ZInQ.Contrib.OneProof.ClearingLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimA scalarMatLim
  scalarMatLim_eq_of_eventually)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} (G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q)

omit [(Ecurve ℓ).IsElliptic] in
/-- The moving character at a Frobenius lift at the orientation (`1`) or its conjugate (`−1`).
PROVED. -/
theorem psi_orient (s : ℕ) (p : HeightOneSpectrum (𝓞 C.K)) {q : ℕ} (hq : q ∈ Fam.Q) (b : Bool)
    (hpb : p = if b then G.C.𝔭 (G.o q) else G.C.𝔭bar (G.o q))
    (φ : Gloc C.K p) (hφ : TauCeti.IsArithFrobeniusLift (p.adicCompletion C.K) φ) :
    G.toFamily.ψ s (locMap C.K (G.toFamily.Sr s) p φ) =
      Multiplicative.ofAdd (if b then (1 : ZMod (2 ^ (2 * s))) else -1) := by
  cases b with
  | true =>
    simp only [↓reduceIte] at hpb ⊢
    subst hpb
    exact G.orient_one s q hq φ hφ
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpb ⊢
    subst hpb
    exact G.orientBar_neg s q hq φ hφ

variable (P : StagedPresentation C D Fam x G.toFamily)
  (S : Set (HeightOneSpectrum (𝓞 C.K)))
  (σ : NewPlaces C.K S (S ∪ graphPlaces G) ≃ Fin P.ps.length × Bool)
  (hσ : ∀ v, P.pl (P.pidx (σ v).1, (σ v).2) = v.1)

omit [(Ecurve ℓ).IsElliptic] in
include hσ in
/-- The moving exponent at the Frobenius of the place of `v`, at the stage `1`. PROVED. -/
theorem xi_one (v : NewPlaces C.K S (S ∪ graphPlaces G)) :
    P.ξ 1 (urFrobElt C.K (newPlace (P.place 1 (P.pidx (σ v).1, (σ v).2))
        (P.hwp 1 (P.pidx (σ v).1, (σ v).2)))) =
      Multiplicative.ofAdd (if ms3_pos G S v then (1 : ZMod (2 ^ (2 * 1))) else -1) := by
  rw [xi_urFrob G P 1 _ v.1 (hσ v) (ms3_φ G S v) (ms3_hφ G S v)]
  exact psi_orient G 1 v.1 (ms3_below G S v).2 (ms3_pos G S v) (ms3_hpos G S v) _
    (ms3_hφ G S v)

omit [(Ecurve ℓ).IsElliptic] in
include hσ in
/-- On the first side of a step the place is the orientation. PROVED. -/
theorem pos_of_side_false (v : NewPlaces C.K S (S ∪ graphPlaces G)) (hc : (σ v).2 = false) :
    ms3_pos G S v = true := by
  have h1 := xi_one G P S σ hσ v
  have h2 := P.xiFrob 1 (P.pidx (σ v).1)
  rw [hc] at h1
  by_contra hne
  rw [Bool.not_eq_true] at hne
  rw [hne] at h1
  have h3 : (Multiplicative.ofAdd (-1 : ZMod (2 ^ (2 * 1))) : Multiplicative (ZMod (2 ^ (2 * 1))))
      = Multiplicative.ofAdd 1 := h1.symm.trans h2
  exact absurd (Multiplicative.ofAdd.injective h3) (by decide)

omit [(Ecurve ℓ).IsElliptic] in
include hσ in
/-- **The first side of each step is the orientation, the second its conjugate**: `ms3_pos v`
holds exactly when `v` is on the first side. PROVED. -/
theorem pos_iff_side (v : NewPlaces C.K S (S ∪ graphPlaces G)) :
    ms3_pos G S v = !(σ v).2 := by
  cases hc : (σ v).2 with
  | false => exact pos_of_side_false G P S σ hσ v hc
  | true =>
    simp only [Bool.not_true]
    by_contra hne
    rw [Bool.not_eq_false] at hne
    set v' := σ.symm ((σ v).1, false) with hv'
    have hσv' : σ v' = ((σ v).1, false) := σ.apply_symm_apply _
    have hpos' := pos_of_side_false G P S σ hσ v' (by rw [hσv'])
    have hq : (ms3_below G S v : ℕ) = (ms3_below G S v' : ℕ) := by
      rw [below_eq_ps G P S (σ v).1.isLt (σ v).2 v (hσ v),
        below_eq_ps G P S (σ v').1.isLt (σ v').2 v' (hσ v'), hσv']
    have e1 := ms3_hpos G S v
    have e2 := ms3_hpos G S v'
    rw [hne] at e1
    rw [hpos'] at e2
    simp only [↓reduceIte] at e1 e2
    have hqq : ms3_below G S v = ms3_below G S v' := Subtype.ext hq
    have hvv : v = v' := Subtype.ext (by rw [e1, e2, hqq])
    have := congrArg Prod.snd (hσv'.symm.trans (congrArg σ hvv.symm))
    rw [hc] at this
    simp at this

omit [(Ecurve ℓ).IsElliptic] in
theorem zAt_zero (q : ℕ) : ((zAt Fam 0 q : Limits.Lambdaˣ) : Limits.Lambda) = (uLam : Lam) := by
  simp [zAt, frobSign, ZInQ.Manuscript.RC.Determinant.sgnChar]

omit [(Ecurve ℓ).IsElliptic] in
theorem zAt_zero_inv (q : ℕ) :
    ((zAt Fam 0 q)⁻¹ : Limits.Lambdaˣ) = (uLam⁻¹ : Lamˣ) := by
  have h : zAt Fam 0 q = (uLam : Lamˣ) := Units.ext (zAt_zero q)
  rw [h]

end I5

section Base

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (NewPlaces Places)
open ZInQ.Manuscript.RC.Determinant (Lam)
open ZInQ.Manuscript.RC.Limits (stageMap)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.OneProof.ClearingLeaf (uLam)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms3Clearing (ms3_below ms3_pos ms3_φ ms3Blocks)
open ZInQ.Contrib.OneProof.ClearingLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimA scalarMatLim
  scalarMatLim_eq_of_eventually)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} (G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q)
  (P : StagedPresentation C D Fam 0 G.toFamily)
  (S : Set (HeightOneSpectrum (𝓞 C.K))) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
  (Ssup : ℕ → Set (HeightOneSpectrum (𝓞 C.K)))
  (full : ∀ i, HasFullTwoTorsion C.K (Ssup i) ((Ecurve ℓ).baseChange C.K))
  (σ : NewPlaces C.K S (S ∪ graphPlaces G) ≃ Fin P.ps.length × Bool)
  (hσ : ∀ v, P.pl (P.pidx (σ v).1, (σ v).2) = v.1)

include hσ in
/-- **The scalar limit of the stage disk blocks at the base address** is the limit family block
`(1 + t)^{ε_v} • Fr − q_v` (tex 5418–5422, 5455–5463). PROVED. -/
theorem I5.stageDiskBlk_lim [∀ s, DecidableEq (Places C.K (P.S₀ s))]
    (v : NewPlaces C.K S (S ∪ graphPlaces G)) :
    scalarMatLim (ulimA U hU) (fun s => (stageDiskBlk P s (σ v).1 (σ v).2).map
      (ZInQ.Manuscript.RC.Limits.stageEquiv s)) = I5.limBlk G P S σ v := by
  refine scalarMatLim_eq_of_eventually hU (Eventually.of_forall fun s => ?_)
  have hpos := I5.pos_iff_side G P S σ hσ v
  refine Matrix.ext fun a b => ?_
  cases hc : (σ v).2 <;>
    simp [stageDiskBlk, I5.limBlk, I5.epsV, hpos, hc, FrobSeq.map, leafFrobΛ, I5.zAt_zero,
      I5.zAt_zero_inv, I5.stageEquiv_mk, Matrix.one_apply] <;>
    split_ifs <;> simp

include hσ in
/-- **The per-place `L.A` match at the stage blocks of the base address** (item 5, stage form):
the per-place basis change `W_v` conjugates the scalar limit of the stage disk blocks into the
local block `A_v` of the limit Frobenius blocks. Kind: PROVED. -/
theorem placeBasis_hA_stage' [∀ s, DecidableEq (Places C.K (P.S₀ s))]
    (hq : ∀ v, Odd (ms3_below G S v : ℕ)) (v : NewPlaces C.K S (S ∪ graphPlaces G)) :
    ∃ w w' : Matrix (Fin 2) (Fin 2) Lam, w * w' = 1 ∧ w' * w = 1 ∧
      w * scalarMatLim (ulimA U hU) (fun s => (stageDiskBlk P s (σ v).1 (σ v).2).map
        (ZInQ.Manuscript.RC.Limits.stageEquiv s)) * w' =
        (ms3Blocks U Ssup full (fun v => v.1) (ms3_pos G S) (ms3_φ G S)
          (fun v => (ms3_below G S v : ℕ)) hq).A v :=
  ⟨I5.Wv G P S U Ssup full σ hσ v, I5.Wv' G P S U Ssup full σ hσ v,
    I5.Wv_mul G P S U hU Ssup full σ hσ v, I5.Wv'_mul G P S U hU Ssup full σ hσ v, by
      rw [I5.stageDiskBlk_lim G P S U hU σ hσ v]
      exact I5.Wv_conj G P S U hU Ssup full σ hσ hq v⟩

end Base

section Package

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Determinant (Lam)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimA scalarMatLim)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (GenuineSelmerPackageV Ms6NV ms6BlocksAtV ms6_below_oddV)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **Item 5 at the package with views, stage form** (for the chain-built source of
clrIn-univ): at every new place `v`, the per-place basis change conjugates the scalar limit of the
base-address stage disk blocks into the local block of `ms6BlocksAtV`. Kind: PROVED. -/
theorem placeBasis_hA_stage (pkg : GenuineSelmerPackageV W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (S : Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (Ssup : ℕ → Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (full : ∀ i, HasFullTwoTorsion pkg.C.K (Ssup i) ((Ecurve ℓ).baseChange pkg.C.K))
    (P : StagedPresentation pkg.C W.toRCData F 0 (pkg.fam Co Ce F hF).Ψ.toFamily)
    [∀ s, DecidableEq (Places pkg.C.K (P.S₀ s))]
    (σ : Ms6NV pkg hF S ≃ Fin P.ps.length × Bool)
    (hσ : ∀ v, P.pl (P.pidx (σ v).1, (σ v).2) = v.1) :
    ∀ v : Ms6NV pkg hF S, ∃ w w' : Matrix (Fin 2) (Fin 2) Lam, w * w' = 1 ∧ w' * w = 1 ∧
      w * scalarMatLim (ulimA (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU)
        (fun s => (stageDiskBlk P s (σ v).1 (σ v).2).map
          (ZInQ.Manuscript.RC.Limits.stageEquiv s)) * w' =
        (ms6BlocksAtV pkg hF S 0 Ssup full).A v :=
  fun v => placeBasis_hA_stage' (pkg.fam Co Ce F hF).Ψ P S (pkg.fam Co Ce F hF).U
    (pkg.fam Co Ce F hF).hU Ssup full σ hσ (fun _ => ms6_below_oddV pkg hF 0 _) v

end Package

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
