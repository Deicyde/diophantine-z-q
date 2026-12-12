import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.AugLim
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.FamSource

/-!
# (R3 · step 3, item 5) The augmentation of the family disk blocks

Manuscript `diophantine_zq.tex`, Lemma 9.7 (tex 5394–5426, 5455–5463). The augmentation of the
family disk block `z_w • Fr − q` at a positive stage is the stage image of
`(1 + t)^{ε_v} • Fr − q_v`: the augmentation kills the sign part of the universal family character,
leaving the moving part `(1 + t)^{ξ_s(Frob_v)}`, and `ξ_s(Frob_v) = ±1` by the orientation of
the genuine moving character (`ε_v = 1` exactly at the orientation, `ms3_pos`).

* `aug_famU` (PROVED): the augmentation of the universal family character is its moving part;
* `famDiskBlk_aug` (PROVED): the stage augmentation of the disk block;
* `xi_urFrob`, `stage_moving_value` (PROVED): the moving value at the Frobenius of a new place;
* `below_eq_ps` (PROVED): `q_v` is the prime of the step;
* `lim_famBlk`, `Wv_conj` (PROVED): the augmented limit block is `(1 + t)^{ε_v} • Fr − q_v`, and
  the limit `W_v` of the stage change-of-basis matrices conjugates it into `A_v`;
* **`placeBasis`**, **`placeBasisInv`** (definitions), **`placeBasis_mul`**,
  **`placeBasisInv_mul`**, **`placeBasis_hA`** (PROVED): the per-place basis change over `Λ[G]`
  and the augmentation match, the hypothesis `hA` of `supportShape_of_blockConj`.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

namespace I5

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap locMap_compat inflMap NewPlaces Places)
open ZInQ.Manuscript.RC.Determinant (Lam SignGroup aug)
open ZInQ.Manuscript.RC.Limits (stageMap)
open ZInQ.Manuscript.RC.MsFamilySelmer (FamRing FamRingA famRingEquiv)
open ZInQ.Contrib.OneProof.Ms2Retained (famToStageA)
open ZInQ.Contrib.OneProof.MsFamilySelmer (famChar famCharStage)
open ZInQ.Contrib.OneProof.ClearingLeaf (uLam)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC.CoefModules (newPlace KS)

theorem stageEquiv_mk (s : ℕ) (a : Lam) :
    ZInQ.Manuscript.RC.Limits.stageEquiv s (stageMk s a) = stageMap s a := by
  simp [ZInQ.Manuscript.RC.Limits.stageEquiv]

theorem aug_of {A G : Type} [CommRing A] [CommGroup G] (g : G) :
    aug (MonoidAlgebra.of A G g) = 1 := by
  simp [aug]

section Scalar

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  (sq : ∀ s, Fam.Q → KS C.K (P.S₀ s))
  (hsq : ∀ s (q : Fam.Q), sq s q ^ 2 =
    algebraMap C.K (KS C.K (P.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
  (hsq0 : ∀ s (q : Fam.Q), sq s q ≠ 0)

omit [(Ecurve ℓ).IsElliptic] [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- **The augmentation of the universal family character is its moving part.** PROVED.
OLD GUARD ONLY (depends on `sq` / `hsq` through `famU`; see `placeBasis_hA`). -/
theorem aug_famU (s : ℕ) (g : GKS C.K (P.S₀ s)) :
    aug ((famU P sq hsq hsq0 s g : (FamRingA s Fam.b)ˣ) : FamRingA s Fam.b) =
      ((P.ψf s s (P.ξ s g) : (HeegnerAlgebra.Acoef s)ˣ) : HeegnerAlgebra.Acoef s) := by
  simp [famU, famCharStage, famChar, ZInQ.Manuscript.RC.CoefModules.charMul_apply]

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- **The stage augmentation of the family disk block** (tex 5418–5422, 5455–5463): at the stage
`s`, `aug (z • Fr − q) = stage image of (1 + t)^ε • Fr − q`, given the moving value at the
Frobenius. PROVED. OLD GUARD ONLY (depends on `sq` / `hsq` through `famU`; see `placeBasis_hA`). -/
theorem famDiskBlk_aug (s : ℕ) (i : ℕ) (c : Bool) (ε : ℤ)
    (hval : ((P.ψf s s (P.ξ s (urFrobElt C.K (newPlace (P.place s (P.pidx i, c))
        (P.hwp s (P.pidx i, c))))) : (HeegnerAlgebra.Acoef s)ˣ) : HeegnerAlgebra.Acoef s) =
      stageMap s ((uLam ^ ε : Lamˣ) : Lam)) :
    ((famDiskBlk P s (famU P sq hsq hsq0 s) i c).map (famToStageA s Fam.b)).map aug =
      ((((uLam ^ ε : Lamˣ) : Lam) • (frobMat C (P.ps.getD i 1)).map PowerSeries.C -
        ((P.ps.getD i 1 : ℕ) : Lam) • (1 : Matrix (Fin 2) (Fin 2) Lam))).map (stageMap s) := by
  refine Matrix.ext fun t t' => ?_
  have hval' : ((P.ψf s s ((Ψ.ψ s) ((inflMap C.K (P.hSr s)) (urFrobElt C.K
      (newPlace (P.place s (P.pidx i, c)) (P.hwp s (P.pidx i, c))))))
        : (HeegnerAlgebra.Acoef s)ˣ) : HeegnerAlgebra.Acoef s) =
      stageMap s ((uLam ^ ε : Lamˣ) : Lam) := hval
  simp [famDiskBlk, famZ, famFr, famToStageA, aug_famU, Matrix.one_apply, stageToFamA,
    stageEquiv_mk, FrobSeq.map, leafFrobΛ, hval']
  split_ifs <;> simp

end Scalar

section Orient

open ZInQ.Contrib.OneProof.Ms3Clearing (ms3_below ms3_pos ms3_prime_eq_of_mem ms3_lies)
open ZInQ.Contrib.OneProof.ClearingLeaf ZInQ.Contrib.OneProof.GenuineSelmer

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} (G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q)
  (P : StagedPresentation C D Fam x G.toFamily)

omit [(Ecurve ℓ).IsElliptic] in
/-- The moving exponent at the Frobenius of a place of the chain is the moving character at a
Frobenius lift there. PROVED. -/
theorem xi_urFrob (s : ℕ) (j : P.ι × Bool) (p : HeightOneSpectrum (𝓞 C.K)) (hp : P.pl j = p)
    (φ : Gloc C.K p) (hφ : TauCeti.IsArithFrobeniusLift (p.adicCompletion C.K) φ) :
    P.ξ s (urFrobElt C.K (newPlace (P.place s j) (P.hwp s j))) =
      G.toFamily.ψ s (locMap C.K (G.toFamily.Sr s) p φ) := by
  subst hp
  have h1 := urFrobElt_eq_locMap (newPlace (P.place s j) (P.hwp s j)) φ hφ
  calc P.ξ s (urFrobElt C.K (newPlace (P.place s j) (P.hwp s j)))
      = G.toFamily.ψ s (inflMap C.K (P.hSr s) (urFrobElt C.K
          (newPlace (P.place s j) (P.hwp s j)))) := rfl
    _ = G.toFamily.ψ s (inflMap C.K (P.hSr s) (locMap C.K (P.S₀ s) (P.pl j) φ)) := by
          rw [h1]
    _ = G.toFamily.ψ s (locMap C.K (G.toFamily.Sr s) (P.pl j) φ) := by
          rw [locMap_compat]

omit [(Ecurve ℓ).IsElliptic] in
/-- **The moving value at the Frobenius of a new place** (tex 5239–5247, 5456–5458): `1 + t` at the
orientation `𝔭_{o(q)}`, `(1 + t)⁻¹` at its conjugate, read in `Λ` at the stage. PROVED. -/
theorem stage_moving_value {s : ℕ} (hs1 : 0 < s) (j : P.ι × Bool)
    (p : HeightOneSpectrum (𝓞 C.K)) (hp : P.pl j = p) {q : ℕ} (hq : q ∈ Fam.Q) (b : Bool)
    (hpb : p = if b then G.C.𝔭 (G.o q) else G.C.𝔭bar (G.o q))
    (φ : Gloc C.K p) (hφ : TauCeti.IsArithFrobeniusLift (p.adicCompletion C.K) φ) :
    ((P.ψf s s (P.ξ s (urFrobElt C.K (newPlace (P.place s j) (P.hwp s j)))) :
        (HeegnerAlgebra.Acoef s)ˣ) : HeegnerAlgebra.Acoef s) =
      stageMap s ((uLam ^ (if b then (1 : ℤ) else -1) : Lamˣ) : Lam) := by
  have : Fact (1 < 2 ^ (2 * s)) := ⟨Nat.one_lt_two_pow (by omega)⟩
  rw [xi_urFrob G P s j p hp φ hφ, P.hψf s]
  cases b with
  | true =>
    simp only [↓reduceIte] at hpb ⊢
    subst hpb
    have h1 := G.orient_one s q hq φ hφ
    change (expU s (genuinePsi G.C (G.r s) (2 * s) (G.ξ₀ s)
      (locMap C.K (G.C.Sr (G.r s)) (G.C.𝔭 (G.o q)) φ)) : HeegnerAlgebra.Acoef s) = _
    rw [h1, zpow_one, ZInQ.Contrib.OneProof.GenuineSelmerB.stageMap_uLam,
      ZInQ.Manuscript.RC.HeegnerAlgebra.unitPowHom_apply, toAdd_ofAdd, ZMod.val_one, pow_one]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpb ⊢
    subst hpb
    have h1 := G.orientBar_neg s q hq φ hφ
    change (expU s (genuinePsi G.C (G.r s) (2 * s) (G.ξ₀ s)
      (locMap C.K (G.C.Sr (G.r s)) (G.C.𝔭bar (G.o q)) φ)) : HeegnerAlgebra.Acoef s) = _
    rw [h1, _root_.zpow_neg_one, ZInQ.Contrib.OneProof.GenuineSelmerB.stageMap_uLam_inv, ofAdd_neg,
      map_inv, ZInQ.Manuscript.RC.HeegnerAlgebra.unitPowHom_apply, toAdd_ofAdd, ZMod.val_one,
      pow_one]

omit [(Ecurve ℓ).IsElliptic] in
/-- **The prime below a new place is the prime of its step** (tex 4142–4146, 5456–5459).
PROVED. -/
theorem below_eq_ps (S : Set (HeightOneSpectrum (𝓞 C.K))) {i : ℕ} (hi : i < P.ps.length)
    (c : Bool) (v : NewPlaces C.K S (S ∪ graphPlaces G))
    (hv : P.pl (P.pidx i, c) = v.1) :
    (ms3_below G S v : ℕ) = P.ps.getD i 1 := by
  have hqQ := (mem_unusedAt.mp (P.mem_unused hi)).1
  have hqp : (P.ps.getD i 1).Prime := (P.hprime _ hqQ).1
  have hcard : Nat.card (𝓞 C.K ⧸ v.1.asIdeal) = P.ps.getD i 1 := by
    rw [← hv]
    cases c
    · exact (P.places 0 i hi).card
    · exact (P.places 0 i hi).card'
  have hmem : (((P.ps.getD i 1 : ℕ) : ℤ) : 𝓞 C.K) ∈ v.1.asIdeal := by
    have : Finite (𝓞 C.K ⧸ v.1.asIdeal) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact hqp.ne_zero)
    have := Fintype.ofFinite (𝓞 C.K ⧸ v.1.asIdeal)
    have h0 : (((P.ps.getD i 1 : ℕ)) : 𝓞 C.K ⧸ v.1.asIdeal) = 0 := by
      rw [← hcard, Nat.card_eq_fintype_card]
      exact Nat.cast_card_eq_zero _
    rw [← Ideal.Quotient.eq_zero_iff_mem, Int.cast_natCast, map_natCast]
    exact h0
  exact (ms3_prime_eq_of_mem v.1 (ZInQ.Contrib.OneProof.Ms3Clearing.ms3_prime G
    (ms3_below G S v).2) hqp (ms3_lies G S v) hmem)

end Orient

/-! ### The basis change at a new place and the augmentation match -/

section Assembly

open ZInQ.Contrib.OneProof.Ms3Clearing (ms3_below ms3_pos ms3_φ ms3_hφ ms3_hpos ms3Blocks
  ms3Blocks_A)
open ZInQ.Contrib.OneProof.ClearingLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA ulimA aug_ulimGA
  ulimA_eq_of_eventually)
open ZInQ.Contrib.OneProof.MsFamilySelmer (StageModels ulimMat stageErr)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion tateBasis)
open ZInQ.Contrib.OneProof.GenuineSelmerB (fix2_ecurve)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} (G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q)
  (P : StagedPresentation C D Fam x G.toFamily)
  (S : Set (HeightOneSpectrum (𝓞 C.K))) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
  (Ssup : ℕ → Set (HeightOneSpectrum (𝓞 C.K)))
  (full : ∀ i, HasFullTwoTorsion C.K (Ssup i) ((Ecurve ℓ).baseChange C.K))
  (σ : NewPlaces C.K S (S ∪ graphPlaces G) ≃ Fin P.ps.length × Bool)
  (hσ : ∀ v, P.pl (P.pidx (σ v).1, (σ v).2) = v.1)

theorem eventually_pos' (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    ∀ᶠ s in (U : Filter ℕ), 0 < s :=
  hU (Filter.eventually_cofinite.mpr ((Set.finite_singleton 0).subset fun s hs => by
    simp only [Set.mem_ofPred_eq, not_lt, Nat.le_zero] at hs
    exact hs))

theorem stageMap_of_stageMk (s : ℕ) {m n : Type} {M N : Matrix m n Lam}
    (h : M.map (stageMk s) = N.map (stageMk s)) : M.map (stageMap s) = N.map (stageMap s) :=
  Matrix.ext fun a b => by
    have := congrArg (ZInQ.Manuscript.RC.Limits.stageEquiv s) (congrFun (congrFun h a) b)
    simpa only [Matrix.map_apply, stageEquiv_mk] using this

/-- The exponent `ε_v = ±1` at a new place (`ms3_pos`). -/
def epsV (v : NewPlaces C.K S (S ∪ graphPlaces G)) : ℤ := if ms3_pos G S v then 1 else -1

/-- The limit of the augmented family disk blocks at `v`: `(1 + t)^{ε_v} • Fr − q`. -/
def limBlk (v : NewPlaces C.K S (S ∪ graphPlaces G)) : Matrix (Fin 2) (Fin 2) Lam :=
  ((uLam ^ epsV G S v : Lamˣ) : Lam) • (frobMat C (P.ps.getD (σ v).1 1)).map PowerSeries.C -
    ((P.ps.getD (σ v).1 1 : ℕ) : Lam) • (1 : Matrix (Fin 2) (Fin 2) Lam)

include hσ in
/-- **The augmented limit of the family disk blocks** (tex 5418–5422, 5455–5463). PROVED.
OLD GUARD ONLY (depends on `sq` / `hsq` through `famU`; see `placeBasis_hA`). -/
theorem lim_famBlk [∀ s, DecidableEq (Places C.K (P.S₀ s))]
    (sq : ∀ s, Fam.Q → KS C.K (P.S₀ s))
    (hsq : ∀ s (q : Fam.Q), sq s q ^ 2 =
      algebraMap C.K (KS C.K (P.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ s (q : Fam.Q), sq s q ≠ 0) (v : NewPlaces C.K S (S ∪ graphPlaces G)) :
    ((StageModels.pack fun s => (famDiskBlk P s (famU P sq hsq hsq0 s) (σ v).1 (σ v).2).map
      (famToStageA s Fam.b)).map (ulimGA U hU)).map aug = limBlk G P S σ v := by
  refine Matrix.ext fun t t' => ?_
  rw [Matrix.map_apply, Matrix.map_apply]
  change aug (ulimGA U hU (fun s => famToStageA s Fam.b
    (famDiskBlk P s (famU P sq hsq hsq0 s) (σ v).1 (σ v).2 t t'))) = _
  rw [aug_ulimGA]
  refine ulimA_eq_of_eventually hU ((eventually_pos' U hU).mono fun s hs => ?_)
  have hval := stage_moving_value G P hs (P.pidx (σ v).1, (σ v).2) v.1 (hσ v)
    (ms3_below G S v).2 (ms3_pos G S v) (ms3_hpos G S v) (ms3_φ G S v) (ms3_hφ G S v)
  have h := congrFun (congrFun (famDiskBlk_aug P sq hsq hsq0 s (σ v).1 (σ v).2 _ hval) t) t'
  exact h

include hσ in
/-- **The basis change at a new place and a positive stage**, in the form of the limit blocks:
`X · Fr · X' ≡ I₂ + 2E_{v,s}` at the stage. PROVED (`stage_basisChange'`, `tateMatrix_eq`). -/
theorem exists_stageW (v : NewPlaces C.K S (S ∪ graphPlaces G)) {s : ℕ} (hs : 0 < s) :
    ∃ X X' : Matrix (Fin 2) (Fin 2) Lam,
      (X * X').map (stageMk s) = 1 ∧ (X' * X).map (stageMk s) = 1 ∧
      (X * (frobMat C (P.ps.getD (σ v).1 1)).map PowerSeries.C * X').map (stageMk s) =
        ((1 : Matrix (Fin 2) (Fin 2) Lam) + (2 : Lam) •
          @stageErr C.K _ _ ((Ecurve ℓ).baseChange C.K) _ _ (full s)
            (locMap C.K (Ssup s) v.1 (ms3_φ G S v)) (@fix2_ecurve ℓ _ C.K _ _ _ (full s) _)).map
          (stageMk s) := by
  have := full s
  obtain ⟨X, X', h1, h2, h3⟩ := stage_basisChange' P hs (σ v).1.isLt (σ v).2 (Ssup s) v.1 (hσ v)
    (ms3_φ G S v) (ms3_hφ G S v)
  refine ⟨X, X', h1, h2, h3.trans ?_⟩
  have hT := ZInQ.Contrib.OneProof.ClearingLeaf.tateMatrix_eq
    (locMap C.K (Ssup s) v.1 (ms3_φ G S v)) (@fix2_ecurve ℓ _ C.K _ _ _ (full s) _)
  change ((LinearMap.toMatrix tateBasis tateBasis
    (ZInQ.Manuscript.RC.LambdaCoef.actLin C.K (Ssup s) ((Ecurve ℓ).baseChange C.K)
      (locMap C.K (Ssup s) v.1 (ms3_φ G S v)))).map PowerSeries.C).map (stageMk s) = _
  rw [hT]
  congr 1
  refine Matrix.ext fun a b => ?_
  simp [stageErr, Matrix.add_apply, Matrix.one_apply]
  exact Or.inl (map_ofNat _ 2)

open Classical in
/-- The stage change-of-basis pair at `v` (`exists_stageW`; the identity at the stage `0`). -/
def stW (v : NewPlaces C.K S (S ∪ graphPlaces G)) (s : ℕ) :
    Matrix (Fin 2) (Fin 2) Lam × Matrix (Fin 2) (Fin 2) Lam :=
  if hs : 0 < s then
    (Classical.choose (exists_stageW G P S Ssup full σ hσ v hs),
      Classical.choose (Classical.choose_spec (exists_stageW G P S Ssup full σ hσ v hs)))
  else (1, 1)

theorem stW_spec (v : NewPlaces C.K S (S ∪ graphPlaces G)) {s : ℕ} (hs : 0 < s) :
    ((stW G P S Ssup full σ hσ v s).1 * (stW G P S Ssup full σ hσ v s).2).map (stageMk s) = 1 ∧
      ((stW G P S Ssup full σ hσ v s).2 * (stW G P S Ssup full σ hσ v s).1).map (stageMk s) = 1 ∧
      ((stW G P S Ssup full σ hσ v s).1 * (frobMat C (P.ps.getD (σ v).1 1)).map PowerSeries.C *
        (stW G P S Ssup full σ hσ v s).2).map (stageMk s) =
        ((1 : Matrix (Fin 2) (Fin 2) Lam) + (2 : Lam) •
          @stageErr C.K _ _ ((Ecurve ℓ).baseChange C.K) _ _ (full s)
            (locMap C.K (Ssup s) v.1 (ms3_φ G S v)) (@fix2_ecurve ℓ _ C.K _ _ _ (full s) _)).map
          (stageMk s) := by
  simp only [stW, hs, ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec (exists_stageW G P S Ssup full σ hσ v hs))

/-- **The basis change at `v`** (the matrix `W` of item 5): the ultralimit of the stage
change-of-basis matrices. Kind: definition. -/
def Wv (v : NewPlaces C.K S (S ∪ graphPlaces G)) : Matrix (Fin 2) (Fin 2) Lam :=
  ulimMat U (fun s => (stW G P S Ssup full σ hσ v s).1)

/-- Its inverse: the ultralimit of the inverse stage matrices. Kind: definition. -/
def Wv' (v : NewPlaces C.K S (S ∪ graphPlaces G)) : Matrix (Fin 2) (Fin 2) Lam :=
  ulimMat U (fun s => (stW G P S Ssup full σ hσ v s).2)

theorem one_map_stageMk (s : ℕ) :
    (1 : Matrix (Fin 2) (Fin 2) Lam).map (stageMk s) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

include hU in
theorem Wv_mul (v : NewPlaces C.K S (S ∪ graphPlaces G)) :
    Wv G P S U Ssup full σ hσ v * Wv' G P S U Ssup full σ hσ v = 1 := by
  rw [Wv, Wv', ← ulimMat_mul', ← ulimMat_const' U (1 : Matrix (Fin 2) (Fin 2) Lam)]
  exact ulimMat_eq_of_stage U hU ((eventually_pos' U hU).mono fun s hs =>
    stageMap_of_stageMk s (by rw [(stW_spec G P S Ssup full σ hσ v hs).1, one_map_stageMk]))

include hU in
theorem Wv'_mul (v : NewPlaces C.K S (S ∪ graphPlaces G)) :
    Wv' G P S U Ssup full σ hσ v * Wv G P S U Ssup full σ hσ v = 1 := by
  rw [Wv, Wv', ← ulimMat_mul', ← ulimMat_const' U (1 : Matrix (Fin 2) (Fin 2) Lam)]
  exact ulimMat_eq_of_stage U hU ((eventually_pos' U hU).mono fun s hs =>
    stageMap_of_stageMk s (by rw [(stW_spec G P S Ssup full σ hσ v hs).2.1, one_map_stageMk]))

include hU in
/-- **The basis change conjugates the limit family block into the local block `A_v`**
(tex 5418–5422, 5455–5463). PROVED. -/
theorem Wv_conj (hq : ∀ v, Odd (ms3_below G S v : ℕ)) (v : NewPlaces C.K S (S ∪ graphPlaces G)) :
    Wv G P S U Ssup full σ hσ v * limBlk G P S σ v * Wv' G P S U Ssup full σ hσ v =
      (ms3Blocks U Ssup full (fun v => v.1) (ms3_pos G S) (ms3_φ G S)
        (fun v => (ms3_below G S v : ℕ)) hq).A v := by
  rw [ms3Blocks_A]
  set X := fun s => (stW G P S Ssup full σ hσ v s).1 with hX
  set X' := fun s => (stW G P S Ssup full σ hσ v s).2 with hX'
  have hq' := below_eq_ps G P S (σ v).1.isLt (σ v).2 v (hσ v)
  calc Wv G P S U Ssup full σ hσ v * limBlk G P S σ v * Wv' G P S U Ssup full σ hσ v
      = ulimMat U (fun s => X s * limBlk G P S σ v) * ulimMat U X' := by
        rw [ulimMat_mul', ulimMat_const']
        rfl
    _ = ulimMat U (fun s => X s * limBlk G P S σ v * X' s) := (ulimMat_mul' U _ _).symm
    _ = _ := by
      refine ulimMat_eq_of_stage U hU ((eventually_pos' U hU).mono fun s hs =>
        stageMap_of_stageMk s ?_)
      obtain ⟨h1, -, h3⟩ := stW_spec G P S Ssup full σ hσ v hs
      have e1 : X s * limBlk G P S σ v * X' s =
          ((uLam ^ epsV G S v : Lamˣ) : Lam) •
            (X s * (frobMat C (P.ps.getD (σ v).1 1)).map PowerSeries.C * X' s) -
          ((P.ps.getD (σ v).1 1 : ℕ) : Lam) • (X s * X' s) := by
        simp only [limBlk, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one]
      rw [e1]
      refine Matrix.ext fun a b => ?_
      have ha := congrFun (congrFun h3 a) b
      have hb := congrFun (congrFun h1 a) b
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub,
        map_mul] at ha hb ⊢
      rw [ha, hb, hq', epsV]
      simp [Matrix.one_apply]

end Assembly

end I5

/-! ### The per-place basis change over the group ring and the support form -/

section Family

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.MsFamilySelmer
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap NewPlaces Places)
open ZInQ.Manuscript.RC.Determinant (Lam SignGroup aug)
open ZInQ.Contrib.OneProof.Ms2Retained (famToStageA)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC.CoefModules (KS)
open ZInQ.Contrib.OneProof.Ms3Clearing (ms3_below ms3_pos ms3_φ ms3Blocks)
open ZInQ.Contrib.OneProof.ClearingLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA)
open ZInQ.Contrib.OneProof.MsFamilySelmer (StageModels)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} (G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q)
  (P : StagedPresentation C D Fam x G.toFamily)
  (S : Set (HeightOneSpectrum (𝓞 C.K))) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
  (Ssup : ℕ → Set (HeightOneSpectrum (𝓞 C.K)))
  (full : ∀ i, HasFullTwoTorsion C.K (Ssup i) ((Ecurve ℓ).baseChange C.K))
  (σ : NewPlaces C.K S (S ∪ graphPlaces G) ≃ Fin P.ps.length × Bool)
  (hσ : ∀ v, P.pl (P.pidx (σ v).1, (σ v).2) = v.1)

/-- **The per-place basis change over the group ring** (item 5, `W`): the ultralimit of the stage
change-of-basis matrices at the new place `v`, as a constant matrix over `Λ[G]`. Kind:
definition. -/
def placeBasis (v : NewPlaces C.K S (S ∪ graphPlaces G)) :
    Matrix (Fin 2) (Fin 2) (MonoidAlgebra Lam (SignGroup Fam.b)) :=
  (I5.Wv G P S U Ssup full σ hσ v).map (algebraMap Lam (MonoidAlgebra Lam (SignGroup Fam.b)))

/-- Its inverse: the ultralimit of the inverse stage matrices. Kind: definition. -/
def placeBasisInv (v : NewPlaces C.K S (S ∪ graphPlaces G)) :
    Matrix (Fin 2) (Fin 2) (MonoidAlgebra Lam (SignGroup Fam.b)) :=
  (I5.Wv' G P S U Ssup full σ hσ v).map (algebraMap Lam (MonoidAlgebra Lam (SignGroup Fam.b)))

include hU in
theorem placeBasis_mul (v : NewPlaces C.K S (S ∪ graphPlaces G)) :
    placeBasis G P S U Ssup full σ hσ v * placeBasisInv G P S U Ssup full σ hσ v = 1 := by
  rw [placeBasis, placeBasisInv, ← Matrix.map_mul, I5.Wv_mul G P S U hU,
    Matrix.map_one _ (map_zero _) (map_one _)]

include hU in
theorem placeBasisInv_mul (v : NewPlaces C.K S (S ∪ graphPlaces G)) :
    placeBasisInv G P S U Ssup full σ hσ v * placeBasis G P S U Ssup full σ hσ v = 1 := by
  rw [placeBasis, placeBasisInv, ← Matrix.map_mul, I5.Wv'_mul G P S U hU,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem I5.map_aug_mul {b : ℕ} (M N : Matrix (Fin 2) (Fin 2) (MonoidAlgebra Lam (SignGroup b))) :
    (M * N).map aug = M.map aug * N.map aug :=
  Matrix.ext fun a c => by simp [Matrix.mul_apply, map_mul]

theorem I5.aug_algebraMap_map {b : ℕ} (M : Matrix (Fin 2) (Fin 2) Lam) :
    (M.map (algebraMap Lam (MonoidAlgebra Lam (SignGroup b)))).map aug = M :=
  Matrix.ext fun a c => by simp

include hU in
/-- **The augmentation match** (item 5, (a)–(c)): the per-place basis change conjugates the limit
of the family disk blocks at `v` into the local block `A_v` of the clearing, after augmentation:
`aug ∘ ulimGA(famZ) = (1 + t)^{ε_v}` with `ε_v` from `ms3_pos`, `q = q_v`, and the leaf's
`Fr` conjugate to `I₂ + 2E_v`. Kind: PROVED.

OLD GUARD ONLY: depends on `sq` / `hsq` / `hfix` (through `famU`), which `not_clearingInputsE3`
refutes at unused-prime addresses. No witness of the weakened `clrIn` may depend on it; the
clrIn-univ route uses `placeBasis_hA_stage` (`AugStage`). -/
theorem placeBasis_hA [∀ s, DecidableEq (Places C.K (P.S₀ s))]
    (sq : ∀ s, Fam.Q → KS C.K (P.S₀ s))
    (hsq : ∀ s (q : Fam.Q), sq s q ^ 2 =
      algebraMap C.K (KS C.K (P.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ s (q : Fam.Q), sq s q ≠ 0) (hq : ∀ v, Odd (ms3_below G S v : ℕ))
    (v : NewPlaces C.K S (S ∪ graphPlaces G)) :
    (placeBasis G P S U Ssup full σ hσ v *
      (StageModels.pack fun s => (famDiskBlk P s (famU P sq hsq hsq0 s) (σ v).1 (σ v).2).map
        (famToStageA s Fam.b)).map (ulimGA U hU) *
      placeBasisInv G P S U Ssup full σ hσ v).map aug =
      (ms3Blocks U Ssup full (fun v => v.1) (ms3_pos G S) (ms3_φ G S)
        (fun v => (ms3_below G S v : ℕ)) hq).A v := by
  rw [I5.map_aug_mul, I5.map_aug_mul, placeBasis, placeBasisInv, I5.aug_algebraMap_map,
    I5.aug_algebraMap_map, I5.lim_famBlk G P S U hU σ hσ sq hsq hsq0 v]
  exact I5.Wv_conj G P S U hU Ssup full σ hσ hq v

end Family

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
