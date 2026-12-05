import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.AugBlock
import ZInQKernel.Contrib.OneProof.Ms3Clearing.Fixed
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate19Staged

/-!
# (R3 · step 3, item 5) The per-place basis change at a stage

Manuscript `diophantine_zq.tex`, Lemma 9.7 (tex 5394–5426, 5455–5463). At a new place `v`, the
family disk block of the staged presentation carries the leaf's Frobenius matrix `Fr = ρ(Fr_q)`
in the basis of the coefficient datum, while the limit Frobenius block `A_v` of the clearing
carries `I₂ + 2E_{v,i}`, the matrix of the same arithmetic Frobenius lift in the basis `tateBasis`
over the corrected support. Both are matrices of one rational element
`g_v = e ∘ decompMap φ_v ∘ e⁻¹` (`gksOfQ_smul_eq_rhoK`), so at every positive stage they are
conjugate. This file proves:

* `ulimMat_mul'`, `ulimMat_const'`, `ulimMat_eq_of_stage` (PROVED): the entrywise ultralimit is
  multiplicative, fixes constants and only sees the stage reductions;
* `locMap_eq_gksOfQ`, `urFrobElt_eq_locMap` (PROVED): a Frobenius lift is the restriction of a
  rational element, and is the unramified Frobenius outside the support;
* **`stage_basisChange`** (PROVED): at every positive stage, change-of-basis matrices `X, X'`
  over `Λ`, inverse to each other at the stage, with `X · Fr · X' ≡ I₂ + 2E` at the stage.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

namespace I5

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap resAbsCont decompMap urRes urFactor
  urFactor_spec NewPlaces Places)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion TateS Lev tateBasis)
open ZInQ.Manuscript.RC.Determinant (Lam)
open ZInQ.Manuscript.RC.Limits (ulimHom ulimHom_apply stageMap)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulim_eq_ulim_of_stageMap)
open ZInQ.Contrib.OneProof.MsFamilySelmer (ulimMat ulimMat_apply ulimHom_const)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (gksOfQ galKOfQ galKOfQ_apply rhoKMatrix)
open ZInQ.Manuscript.RC.KummerMaps (tateGalToQ tateGalToQ_apply)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frobElt eUr frobElt_eUr)
open scoped PowerSeries.WithPiTopology

/-! ### Entrywise ultralimits -/

section Ulim

variable (U : Ultrafilter ℕ)

theorem ulimMat_mul' {m n o : Type} [Fintype n] (A : ℕ → Matrix m n Lam)
    (B : ℕ → Matrix n o Lam) :
    ulimMat U (fun k => A k * B k) = ulimMat U A * ulimMat U B := by
  refine Matrix.ext fun i j => ?_
  have h : (fun k => (A k * B k) i j) = ∑ l, (fun k => A k i l) * (fun k => B k l j) := by
    funext k
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply]
  rw [ulimMat_apply, h, map_sum, Matrix.mul_apply]
  simp only [map_mul, ulimMat_apply]

theorem ulimMat_const' {m n : Type} (M : Matrix m n Lam) : ulimMat U (fun _ => M) = M := by
  refine Matrix.ext fun i j => ?_
  rw [ulimMat_apply]
  exact ulimHom_const U (M i j)

theorem ulimMat_eq_of_stage (hU : (U : Filter ℕ) ≤ cofinite) {m n : Type}
    {A B : ℕ → Matrix m n Lam}
    (h : ∀ᶠ k in (U : Filter ℕ), (A k).map (stageMap k) = (B k).map (stageMap k)) :
    ulimMat U A = ulimMat U B := by
  refine Matrix.ext fun i j => ?_
  rw [ulimMat_apply, ulimMat_apply, ulimHom_apply, ulimHom_apply]
  exact ulim_eq_ulim_of_stageMap hU (h.mono fun k hk => congrFun (congrFun hk i) j)

end Ulim

/-! ### Two bases of one module -/

section Bases

theorem toLin'_conj {k M : Type} [CommRing k] [AddCommGroup M] [Module k M]
    (e b : M ≃ₗ[k] (Fin 2 → k)) (f : M →ₗ[k] M) (F G : Matrix (Fin 2) (Fin 2) k)
    (hF : ∀ x, e (f x) = Matrix.toLin' F (e x)) (hG : ∀ x, b (f x) = Matrix.toLin' G (b x)) :
    F = LinearMap.toMatrix' (e.toLinearMap ∘ₗ b.symm.toLinearMap) * G *
      LinearMap.toMatrix' (b.toLinearMap ∘ₗ e.symm.toLinearMap) := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun y => ?_
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← hG, LinearEquiv.symm_apply_apply, hF, LinearEquiv.apply_symm_apply]

theorem toMatrix'_equiv_mul {k M : Type} [CommRing k] [AddCommGroup M] [Module k M]
    (e b : M ≃ₗ[k] (Fin 2 → k)) :
    LinearMap.toMatrix' (e.toLinearMap ∘ₗ b.symm.toLinearMap) *
      LinearMap.toMatrix' (b.toLinearMap ∘ₗ e.symm.toLinearMap) = 1 := by
  rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
  congr 1
  refine LinearMap.ext fun y => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply, LinearMap.id_apply]

theorem toMatrix_basis_conj {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (b b' : Module.Basis (Fin 2) R M) (f : M →ₗ[R] M) :
    LinearMap.toMatrix b b f = b.toMatrix b' * LinearMap.toMatrix b' b' f * b'.toMatrix b :=
  (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b b' b b' f).symm

end Bases

/-! ### A Frobenius lift is the restriction of a rational element -/

section Frob

variable {K : Type} [Field K] [NumberField K]

/-- The rational element of a local Galois element at `v`: `e ∘ decompMap φ ∘ e⁻¹`. -/
def ratOf (e : AlgebraicClosure K ≃ₐ[ℚ] ZInQ.Manuscript.RC.PrintsArith.Qbar)
    (v : HeightOneSpectrum (𝓞 K)) (φ : Gloc K v) : ZInQ.Manuscript.RC.PrintsArith.GalQ :=
  tateGalToQ e (decompMap K v φ)

theorem ratOf_fix (e : AlgebraicClosure K ≃ₐ[ℚ] ZInQ.Manuscript.RC.PrintsArith.Qbar)
    (v : HeightOneSpectrum (𝓞 K)) (φ : Gloc K v) (x : K) :
    ratOf e v φ (e (algebraMap K (AlgebraicClosure K) x)) = e (algebraMap K (AlgebraicClosure K) x) := by
  rw [ratOf]
  erw [tateGalToQ_apply, AlgEquiv.symm_apply_apply, AlgEquiv.commutes]

/-- **The localization of `φ` is the restriction of `ratOf φ`**, at every support. PROVED. -/
theorem locMap_eq_gksOfQ (S : Set (HeightOneSpectrum (𝓞 K)))
    (e : AlgebraicClosure K ≃ₐ[ℚ] ZInQ.Manuscript.RC.PrintsArith.Qbar)
    (v : HeightOneSpectrum (𝓞 K)) (φ : Gloc K v) :
    locMap K S v φ = gksOfQ S e (ratOf e v φ) (ratOf_fix e v φ) := by
  have h1 : locMap K S v φ = resAbsCont K S (decompMap K v φ) := rfl
  have h2 : galKOfQ e (ratOf e v φ) (ratOf_fix e v φ) = decompMap K v φ := by
    refine AlgEquiv.ext fun y => ?_
    erw [galKOfQ_apply, ratOf, tateGalToQ_apply, AlgEquiv.symm_apply_apply,
      AlgEquiv.symm_apply_apply]
  rw [h1]
  exact (congrArg (resAbsCont K S) h2).symm

/-- **The unramified Frobenius is the localization of any arithmetic Frobenius lift.** PROVED. -/
theorem urFrobElt_eq_locMap {S₀ S : Set (HeightOneSpectrum (𝓞 K))} (w : NewPlaces K S₀ S)
    (φ : Gloc K w.1) (hφ : TauCeti.IsArithFrobeniusLift (w.1.adicCompletion K) φ) :
    urFrobElt K w = locMap K S₀ w.1 φ := by
  have h : urRes K w.1 φ = frobElt (eUr K w.1) := by
    rw [frobElt_eUr]
    exact hφ
  change urFactor K w (frobElt (eUr K w.1)) = _
  rw [urFactor_spec K w φ, h]

end Frob

/-! ### The basis change at a stage -/

section Stage

open ZInQ.Contrib.CloudB3RC53.Duality (baseChangeAct)
open ZInQ.Manuscript.RC.CoefModules (newPlace)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ)

/-- A chosen lift `A_s → Λ` of the stage ring. -/
def liftS (s : ℕ) : StageRing s → Lam :=
  Function.surjInv (Ideal.Quotient.mk_surjective (I := ZInQ.Manuscript.RC.Limits.stageIdeal s))

theorem stageMk_liftS (s : ℕ) (a : StageRing s) : stageMk s (liftS s a) = a :=
  Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := ZInQ.Manuscript.RC.Limits.stageIdeal s)) a

theorem map_liftS (s : ℕ) {m n : Type} (Y : Matrix m n (StageRing s)) :
    (Y.map (liftS s)).map (stageMk s) = Y :=
  Matrix.ext fun a b => stageMk_liftS s (Y a b)

omit [(Ecurve ℓ).IsElliptic] in
theorem two_mats {k : Type} [CommRing k] (A A' R Fr Pm Pm' T : Matrix (Fin 2) (Fin 2) k)
    (hA'A : A' * A = 1) (hFr : Fr = A * R * A') (hT : T = Pm * R * Pm') :
    T = Pm * A' * Fr * (A * Pm') := by
  rw [hT, hFr]
  have h : Pm * A' * (A * R * A') * (A * Pm') = Pm * (A' * A) * R * (A' * A) * Pm' := by
    simp only [Matrix.mul_assoc]
  rw [h, hA'A]
  simp only [Matrix.mul_one]

/-- **The basis change at a stage** (tex 5394–5426, 5455–5463): at a positive stage `s`, for an
arithmetic Frobenius lift `φ` at the place of the `i`-th step on side `c`, there are matrices
`X, X'` over `Λ`, inverse to each other at the stage, with
`X · Fr · X' ≡ (matrix of φ in tateBasis over K_{S'})` at the stage, `Fr = ρ(Fr_q)` the leaf's
matrix and `S'` any support over which `E[2^∞]` is rational. Kind: PROVED. -/
theorem stage_basisChange {s : ℕ} (hs1 : 0 < s) {i : ℕ} (hi : i < P.ps.length) (c : Bool)
    (Ssup : Set (HeightOneSpectrum (𝓞 C.K)))
    [HasFullTwoTorsion C.K Ssup ((Ecurve ℓ).baseChange C.K)]
    (φ : Gloc C.K (P.pl (P.pidx i, c)))
    (hφ : TauCeti.IsArithFrobeniusLift ((P.pl (P.pidx i, c)).adicCompletion C.K) φ) :
    ∃ X X' : Matrix (Fin 2) (Fin 2) Lam,
      (X * X').map (stageMk s) = 1 ∧ (X' * X).map (stageMk s) = 1 ∧
      (X * (frobMat C (P.ps.getD i 1)).map PowerSeries.C * X').map (stageMk s) =
        ((tateMat (tateBasis (K := C.K) (S := Ssup) (W := (Ecurve ℓ).baseChange C.K))
          (locMap C.K Ssup (P.pl (P.pidx i, c)) φ)).map PowerSeries.C).map (stageMk s) := by
  obtain ⟨e₁, e₂, he⟩ := staged_stageBases P hs1
  set w := newPlace (P.place s (P.pidx i, c)) (P.hwp s (P.pidx i, c)) with hw
  set e := if c then e₂ i else e₁ i with he_def
  set Frs := ((leafFrobΛ C Fam x P.ps).map (stageMk s)).Fr i with hFrs
  have hFr : FrobMatrixAt e w Frs := by
    cases c
    · exact (he i hi).1.frobMatrix
    · exact (he i hi).2.frobMatrix
  set g := ratOf C.e (P.pl (P.pidx i, c)) φ with hg
  set b0 := stageBasis (tateBasisAt C (P.S₀ s)) s with hb0
  have hb0F : ∀ y, b0 (baseChangeAct (StageRing s) _ (urFrobElt C.K w) y) =
      Matrix.toLin' ((rhoKMatrix C.S (Ecurve ℓ) C.e g).map (stageC s)) (b0 y) := by
    intro y
    rw [hb0, stageBasis_baseChangeAct, urFrobElt_eq_locMap w φ hφ, locMap_eq_gksOfQ _ C.e,
      tateMat_tateBasisAt]
  have hconj := toLin'_conj e b0 _ Frs _ hFr hb0F
  set A := LinearMap.toMatrix' (e.toLinearMap ∘ₗ b0.symm.toLinearMap) with hA
  set A' := LinearMap.toMatrix' (b0.toLinearMap ∘ₗ e.symm.toLinearMap) with hA'
  have hAA : A * A' = 1 := toMatrix'_equiv_mul e b0
  have hA'A : A' * A = 1 := toMatrix'_equiv_mul b0 e
  set tB := tateBasis (K := C.K) (S := Ssup) (W := (Ecurve ℓ).baseChange C.K) with htB
  set bAt := tateBasisAt C Ssup with hbAt
  have hT : tateMat tB (locMap C.K Ssup (P.pl (P.pidx i, c)) φ) =
      tB.toMatrix bAt * rhoKMatrix C.S (Ecurve ℓ) C.e g * bAt.toMatrix tB := by
    rw [tateMat, toMatrix_basis_conj tB bAt]
    congr 2
    rw [← tateMat, locMap_eq_gksOfQ _ C.e, hbAt, tateMat_tateBasisAt]
  have hPP : tB.toMatrix bAt * bAt.toMatrix tB = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hP'P : bAt.toMatrix tB * tB.toMatrix bAt = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  set Pm := (tB.toMatrix bAt).map (stageC s) with hPm
  set Pm' := (bAt.toMatrix tB).map (stageC s) with hPm'
  have hTs : (tateMat tB (locMap C.K Ssup (P.pl (P.pidx i, c)) φ)).map (stageC s) =
      Pm * (rhoKMatrix C.S (Ecurve ℓ) C.e g).map (stageC s) * Pm' := by
    rw [hT, Matrix.map_mul, Matrix.map_mul]
  have hkey := two_mats A A' _ Frs Pm Pm' _ hA'A hconj hTs
  have hPPs : Pm * Pm' = 1 := by
    rw [hPm, hPm', ← Matrix.map_mul, hPP, Matrix.map_one _ (map_zero _) (map_one _)]
  have hP'Ps : Pm' * Pm = 1 := by
    rw [hPm, hPm', ← Matrix.map_mul, hP'P, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨(Pm * A').map (liftS s), (A * Pm').map (liftS s), ?_, ?_, ?_⟩
  · rw [Matrix.map_mul, map_liftS, map_liftS]
    calc Pm * A' * (A * Pm') = Pm * (A' * A) * Pm' := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hA'A, Matrix.mul_one, hPPs]
  · rw [Matrix.map_mul, map_liftS, map_liftS]
    calc A * Pm' * (Pm * A') = A * (Pm' * Pm) * A' := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP'Ps, Matrix.mul_one, hAA]
  · rw [Matrix.map_mul, Matrix.map_mul, map_liftS, map_liftS, Matrix.map_map]
    exact hkey.symm

/-- `stage_basisChange` at a place given up to equality. Kind: PROVED. -/
theorem stage_basisChange' {s : ℕ} (hs1 : 0 < s) {i : ℕ} (hi : i < P.ps.length) (c : Bool)
    (Ssup : Set (HeightOneSpectrum (𝓞 C.K)))
    [HasFullTwoTorsion C.K Ssup ((Ecurve ℓ).baseChange C.K)]
    (p : HeightOneSpectrum (𝓞 C.K)) (hp : P.pl (P.pidx i, c) = p) (φ : Gloc C.K p)
    (hφ : TauCeti.IsArithFrobeniusLift (p.adicCompletion C.K) φ) :
    ∃ X X' : Matrix (Fin 2) (Fin 2) Lam,
      (X * X').map (stageMk s) = 1 ∧ (X' * X).map (stageMk s) = 1 ∧
      (X * (frobMat C (P.ps.getD i 1)).map PowerSeries.C * X').map (stageMk s) =
        ((tateMat (tateBasis (K := C.K) (S := Ssup) (W := (Ecurve ℓ).baseChange C.K))
          (locMap C.K Ssup p φ)).map PowerSeries.C).map (stageMk s) := by
  subst hp
  exact stage_basisChange P hs1 hi c Ssup φ hφ

end Stage

end I5

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
