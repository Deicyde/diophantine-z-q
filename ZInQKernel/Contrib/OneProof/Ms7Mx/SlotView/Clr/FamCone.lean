import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.StageCone
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.FrobBaseChange
import ZInQKernel.Contrib.OneProof.MsFamilySelmer.FamilyStage

/-!
# (R3 · step 1) The family switches retract onto the family singular disks

Manuscript `diophantine_zq.tex`, Lemma 9.7 (tex 5394–5420) over the family ring `R[G]`: relaxing
the `i`-th graph prime changes the family stage complex `famCxG … T` by the two rank-two singular
disks with the family Frobenius. The switch is main's `famSwG`.

* `famBasis` (definition): the `R[G]`-basis of the family unramified module at a place, the base
  change (`baseChangeBasis`) of a stage basis along `StageRing s → A_s[G]`, transported along
  `famRingEquiv`;
* `famBasis_frob` (PROVED): the Frobenius is `z • F` in it, with `F` the stage matrix mapped and
  `z` the family character's value at the Frobenius;
* **`famStep_retract`** (PROVED, counted inputs only: `MilneADT_I_2_8`, `IwasawaGenerators`, the
  proved `GenuineCochainsInjective`): the quotient of the family switch at the `i`-th graph prime
  is a `GRetract` of `twoSingCx` over `R[G]` with the leaf's stage Frobenius matrix (the same at
  both places) and the family character values.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.MsFamilySelmer
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Limits (GRetract)
open ZInQ.Manuscript.RC.Local (twoSingCx IwasawaGenerators)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.Duality (baseChangeAct)
open scoped PowerSeries.WithPiTopology
open NumberField TensorProduct
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.PairedFunctional

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-- The stage ring into the family coefficient ring: `StageRing s ≃ A_s → A_s[G]`. -/
def stageToFamA (s b : ℕ) : StageRing s →+* FamRingA s b :=
  (algebraMap (Acoef s) (FamRingA s b)).comp (Limits.stageEquiv s).toRingHom

section Basis

/-- Local instance-path alignment (this section only): read the semiring structures of `A_s[G]`
through its `CommRing`, as the generic lemmas do. Not global. -/
local instance (priority := high) famRingA_commSemiring (s b : ℕ) :
    CommSemiring (FamRingA s b) := CommRing.toCommSemiring

local instance (priority := high) famRingA_semiring (s b : ℕ) :
    Semiring (FamRingA s b) := CommSemiring.toSemiring

variable {K : Type} [Field K] [NumberField K] {S₀ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) (s b : ℕ) (αG : GKS K S₀ →* (FamRingA s b)ˣ)

/-- The stage basis base-changed to `A_s[G]`, read on `(A_s[G] ⊗ T)(αG)`. -/
def famBasisA (e : StageRing s ⊗[ℤ] TorsS K S₀ W ((2 ^ s : ℕ) : ℤ) ≃ₗ[StageRing s]
      (Fin 2 → StageRing s)) :
    FamMcoef K S₀ W s b αG ≃ₗ[FamRingA s b] (Fin 2 → FamRingA s b) := by
  exact baseChangeBasis (k' := FamRingA s b) (stageToFamA s b) e

/-- **The family basis** of `(A_s[G] ⊗ T)(αG)` over `R[G]`, from a stage basis `e`. -/
def famBasis (e : StageRing s ⊗[ℤ] TorsS K S₀ W ((2 ^ s : ℕ) : ℤ) ≃ₗ[StageRing s]
      (Fin 2 → StageRing s)) :
    FamMcoef K S₀ W s b αG ≃ₗ[FamRing s b] (Fin 2 → FamRing s b) where
  toFun x t := (famRingEquiv s b).symm (famBasisA W s b αG e x t)
  invFun u := (famBasisA W s b αG e).symm (fun t => famRingEquiv s b (u t))
  map_add' x y := by
    funext t
    simp only [map_add, Pi.add_apply]
  map_smul' r x := by
    funext t
    change (famRingEquiv s b).symm (famBasisA W s b αG e ((famRingEquiv s b r) • x) t) = _
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply,
      RingHom.id_apply]
  left_inv x := by
    simp only [RingEquiv.apply_symm_apply]
    exact (famBasisA W s b αG e).symm_apply_apply x
  right_inv u := by
    funext t
    simp only [LinearEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]

omit [NumberField K] in
theorem famBasis_apply (e : StageRing s ⊗[ℤ] TorsS K S₀ W ((2 ^ s : ℕ) : ℤ) ≃ₗ[StageRing s]
      (Fin 2 → StageRing s)) (x : FamMcoef K S₀ W s b αG) (t : Fin 2) :
    famBasis W s b αG e x t = (famRingEquiv s b).symm (famBasisA W s b αG e x t) :=
  rfl

omit [NumberField K] in
/-- The Galois action in the base-changed basis over `A_s[G]`. PROVED. -/
theorem famBasisA_smul (e : StageRing s ⊗[ℤ] TorsS K S₀ W ((2 ^ s : ℕ) : ℤ) ≃ₗ[StageRing s]
      (Fin 2 → StageRing s)) (g : GKS K S₀) (F' : Matrix (Fin 2) (Fin 2) (FamRingA s b))
    (hF' : ∀ y, baseChangeBasis (k' := FamRingA s b) (stageToFamA s b) e
      (baseChangeAct (FamRingA s b) (TorsS K S₀ W ((2 ^ s : ℕ) : ℤ)) g y) =
        Matrix.toLin' F' (baseChangeBasis (k' := FamRingA s b) (stageToFamA s b) e y))
    (x : CoefMod (FamRingA s b) αG (TorsS K S₀ W ((2 ^ s : ℕ) : ℤ))) :
    baseChangeBasis (k' := FamRingA s b) (stageToFamA s b) e (g • x) =
      Matrix.toLin' (((αG g : (FamRingA s b)ˣ) : FamRingA s b) • F')
        (baseChangeBasis (k' := FamRingA s b) (stageToFamA s b) e x) := by
  rw [CoefMod.smul_def, CoefMod.act_apply, map_smul, map_smul, LinearMap.smul_apply]
  exact congrArg (((αG g : (FamRingA s b)ˣ) : FamRingA s b) • ·) (hF' x)

end Basis

section BasisFrob

variable {K : Type} [Field K] [NumberField K] {S₀ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) (s b : ℕ) (αG : GKS K S₀ →* (FamRingA s b)ˣ)

omit [NumberField K] in
/-- **The Galois action in the family basis over `R[G]`**: `g` acts by `z • F` with
`z = αG(g)` and `F = F'` read through `famRingEquiv`. PROVED. -/
theorem famBasis_smul (e : StageRing s ⊗[ℤ] TorsS K S₀ W ((2 ^ s : ℕ) : ℤ) ≃ₗ[StageRing s]
      (Fin 2 → StageRing s)) (g : GKS K S₀) (F' : Matrix (Fin 2) (Fin 2) (FamRingA s b))
    (hF' : ∀ y, baseChangeBasis (k' := FamRingA s b) (stageToFamA s b) e
      (baseChangeAct (FamRingA s b) (TorsS K S₀ W ((2 ^ s : ℕ) : ℤ)) g y) =
        Matrix.toLin' F' (baseChangeBasis (k' := FamRingA s b) (stageToFamA s b) e y))
    (x : FamMcoef K S₀ W s b αG) :
    famBasis W s b αG e (g • x) =
      Matrix.toLin' ((famRingEquiv s b).symm ((αG g : (FamRingA s b)ˣ) : FamRingA s b) •
        F'.map (famRingEquiv s b).symm) (famBasis W s b αG e x) := by
  funext t
  rw [famBasis_apply]
  have h := congrFun (famBasisA_smul W s b αG e g F' hF' x) t
  change (famRingEquiv s b).symm (baseChangeBasis (k' := FamRingA s b) (stageToFamA s b) e
    (g • x) t) = _
  rw [h]
  simp only [famBasis_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, map_sum, map_mul]
  rfl

/-- **The Frobenius of the family unramified module in the family basis.** PROVED. -/
theorem famBasis_frob {S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))}
    (e : StageRing s ⊗[ℤ] TorsS K S₀ W ((2 ^ s : ℕ) : ℤ) ≃ₗ[StageRing s]
      (Fin 2 → StageRing s)) (w : NewPlaces K S₀ S) (F' : Matrix (Fin 2) (Fin 2) (FamRingA s b))
    (hF' : ∀ y, baseChangeBasis (k' := FamRingA s b) (stageToFamA s b) e
      (baseChangeAct (FamRingA s b) (TorsS K S₀ W ((2 ^ s : ℕ) : ℤ)) (urFrobElt K w) y) =
        Matrix.toLin' F' (baseChangeBasis (k' := FamRingA s b) (stageToFamA s b) e y))
    (v : (urRep (FamRing s b) (FamMcoef K S₀ W s b αG) w).V) :
    famBasis W s b αG e (ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.frob
        (ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.eUr K w.1)
        (urRep (FamRing s b) (FamMcoef K S₀ W s b αG) w) v) =
      Matrix.toLin' ((famRingEquiv s b).symm
          ((αG (urFrobElt K w) : (FamRingA s b)ˣ) : FamRingA s b) • F'.map (famRingEquiv s b).symm)
        (famBasis W s b αG e v) :=
  famBasis_smul W s b αG e (urFrobElt K w) F' hF' v

end BasisFrob

section Retract

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- The family Frobenius matrix of the `i`-th step: the leaf's stage matrix, read in `R[G]`. -/
def famFr (s i : ℕ) : Matrix (Fin 2) (Fin 2) (FamRing s Fam.b) :=
  ((((leafFrobΛ C Fam x P.ps).map (stageMk s)).Fr i).map (stageToFamA s Fam.b)).map
    (famRingEquiv s Fam.b).symm

/-- The family character value at the Frobenius of a chain place, read in `R[G]`. -/
def famZ (s : ℕ) (αG : GKS C.K (P.S₀ s) →* (FamRingA s Fam.b)ˣ) (j : P.ι × Bool) :
    FamRing s Fam.b :=
  (famRingEquiv s Fam.b).symm
    ((αG (urFrobElt C.K (newPlace (P.place s j) (P.hwp s j))) : (FamRingA s Fam.b)ˣ) :
      FamRingA s Fam.b)

/-- The first stage basis of the steps (`staged_stageBases`). -/
def stageE₁ {s : ℕ} (hs1 : 0 < s) := Classical.choose (staged_stageBases P hs1)

/-- The second stage basis of the steps (`staged_stageBases`). -/
def stageE₂ {s : ℕ} (hs1 : 0 < s) := Classical.choose (Classical.choose_spec (staged_stageBases P hs1))

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
theorem stageE_spec {s : ℕ} (hs1 : 0 < s) {i : ℕ} (hi : i < P.ps.length) :
    StageFrobInput (stageE₁ P hs1 i) (stageRingChar s (P.alphaF s s))
        (newPlace (P.place s (P.pidx i, false)) (P.hwp s (P.pidx i, false)))
        (((leafFrobΛ C Fam x P.ps).map (stageMk s)).Fr i)
        (((leafFrobΛ C Fam x P.ps).map (stageMk s)).z i) ∧
      StageFrobInput (stageE₂ P hs1 i) (stageRingChar s (P.alphaF s s))
        (newPlace (P.place s (P.pidx i, true)) (P.hwp s (P.pidx i, true)))
        (((leafFrobΛ C Fam x P.ps).map (stageMk s)).Fr i)
        (((leafFrobΛ C Fam x P.ps).map (stageMk s)).zi i) :=
  Classical.choose_spec (Classical.choose_spec (staged_stageBases P hs1)) i hi

omit [(Ecurve ℓ).IsElliptic] [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- **The Frobenius of `famXG` in the family basis** at a chain place. PROVED. -/
theorem famXG_frob (s : ℕ) (αG : GKS C.K (P.S₀ s) →* (FamRingA s Fam.b)ˣ) [IsOpenKer αG]
    (e : StageRing s ⊗[ℤ] TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)
      ≃ₗ[StageRing s] (Fin 2 → StageRing s)) (j : P.ι × Bool)
    (F : Matrix (Fin 2) (Fin 2) (StageRing s))
    (hF : FrobMatrixAt e (newPlace (P.place s j) (P.hwp s j)) F)
    (v : (famXG P s αG j).V) :
    famBasis ((Ecurve ℓ).baseChange C.K) s Fam.b αG e
        (ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.frob
          (ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.eUr C.K (P.place s j).1) (famXG P s αG j) v) =
      Matrix.toLin' (famZ P s αG j • ((F.map (stageToFamA s Fam.b)).map (famRingEquiv s Fam.b).symm))
        (famBasis ((Ecurve ℓ).baseChange C.K) s Fam.b αG e v) := by
  have hF' := frobMatrixAt_baseChange (k' := FamRingA s Fam.b) (stageToFamA s Fam.b) e
    (urFrobElt C.K (newPlace (P.place s j) (P.hwp s j))) F hF
  have h := famBasis_frob ((Ecurve ℓ).baseChange C.K) s Fam.b αG e
    (newPlace (P.place s j) (P.hwp s j)) _ hF' v
  exact h

/-- **The family stage cone of one step** (Lemma 9.7 over `R[G]`, tex 5394–5420): the quotient
of the family switch at the `i`-th graph prime retracts onto the two family singular disks, with
the leaf's stage Frobenius matrix (the same at both places) and the family character values.
PROVED from `MilneADT_I_2_8`, `IwasawaGenerators` and the proved `GenuineCochainsInjective`. -/
theorem famStep_retract (h28 : Limits.MilneADT_I_2_8) (hI : IwasawaGenerators) {s : ℕ}
    (hs1 : 0 < s) (αG : GKS C.K (P.S₀ s) →* (FamRingA s Fam.b)ˣ) [IsOpenKer αG]
    [Module.Injective (FamRing s Fam.b) (FamRing s Fam.b)] (hloc : Loc2NHyp P s αG)
    (T : Finset P.ι) {i : ℕ} (hi : i < P.ps.length) (hT : P.pidx i ∉ T) :
    Nonempty (GRetract (famSwG P s αG hloc T (P.pidx i)).quotientCx
      (twoSingCx (famFr P s i) (P.ps.getD i 1) (famZ P s αG (P.pidx i, false))
        (famZ P s αG (P.pidx i, true)))) := by
  have : NeZero s := ⟨hs1.ne'⟩
  have : Finite (FamRing s Fam.b) :=
    @Module.finite_of_finite (StageRing s) (FamRing s Fam.b) _ _ _ _ _
  have : IsArtinianRing (FamRing s Fam.b) :=
    IsArtinianRing.of_finite (FamRing s Fam.b) (FamRing s Fam.b)
  have : Module.Free (FamRing s Fam.b) (famMG P s αG) :=
    famMcoef_free (W := (Ecurve ℓ).baseChange C.K) αG (scalarBasisA P s)
  refine exists_suppSwitchRetractS_milne C.K (P.S₀ s) (P.S s) (FamRing s Fam.b) (famMG P s αG)
    (famCondsG P s αG hloc) (P.place s) (famXG P s αG) (famEUG P s αG) h28 hI
    Local.genuineCochainsInjective_proved
    (exists_two_pow_smul_inflMod (P.hS s) ((Ecurve ℓ).baseChange C.K) s αG)
    T (P.pidx i) hT (P.ps.getD i 1) ?_ _ _ _
    (fun j => urId (P.hS s) (FamRing s Fam.b)
      (FamMcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s Fam.b αG)
      (newPlace (P.place s j) (P.hwp s j)))
    (fun j => urId_compat (P.hS s) (FamRing s Fam.b)
      (FamMcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s Fam.b αG) (P.place s j) (P.hwp s j))
    (fun j => urId_bijective (FamRing s Fam.b)
      (FamMcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s Fam.b αG) (P.hS s)
      (newPlace (P.place s j) (P.hwp s j))) ?_ (fun j => famEUG_i P s αG j) ?_ ?_ ?_ ?_
  · obtain ⟨hqQ, -⟩ := mem_unusedAt.mp (P.mem_unused hi)
    exact (P.hprime _ hqQ).1.odd_of_ne_two (P.hprime _ hqQ).2
  · intro c
    cases c
    · exact (P.places s i hi).card.symm
    · exact (P.places s i hi).card'.symm
  · exact famBasis ((Ecurve ℓ).baseChange C.K) s Fam.b αG (stageE₁ P hs1 i)
  · intro v
    exact famXG_frob P s αG (stageE₁ P hs1 i) (P.pidx i, false) _
      (stageE_spec P hs1 hi).1.frobMatrix v
  · exact famBasis ((Ecurve ℓ).baseChange C.K) s Fam.b αG (stageE₂ P hs1 i)
  · intro v
    exact famXG_frob P s αG (stageE₂ P hs1 i) (P.pidx i, true) _
      (stageE_spec P hs1 hi).2.frobMatrix v

/-- **(R3 · step 2) The family chain data** (tex 4142–4194, 5394–5420 over `R[G]`): the
model-level homotopy-transfer data along the family switches `famSwG`, relaxing the graph primes
`P.pidx 0, …` in order; the step retractions are `famStep_retract`, with the leaf's stage
Frobenius matrices and the family character values; the model of `C_∅` and the relaxed family
classes and functionals are given (as in main's `stagedSteps`). Main's chain machinery on
`CMChainData` (generic in the ring) then transfers the model along the chain. Kind: definition. -/
def famChain (h28 : Limits.MilneADT_I_2_8) (hI : IwasawaGenerators) {s : ℕ} (hs1 : 0 < s)
    (αG : GKS C.K (P.S₀ s) →* (FamRingA s Fam.b)ˣ) [IsOpenKer αG]
    [Module.Injective (FamRing s Fam.b) (FamRing s Fam.b)] (hloc : Loc2NHyp P s αG)
    (m0 m1 m2 : ℕ) (st0 : CMState m0 m1 m2 (famCxG P s αG hloc ∅) 0)
    (zR : ∀ i, (famCxG P s αG hloc (insert (P.pidx i) (chainT P.pidx i))).X 1)
    (hzR : ∀ i, (famCxG P s αG hloc (insert (P.pidx i) (chainT P.pidx i))).d 1 2 rfl (zR i) = 0)
    (lamR : ∀ i, (famCxG P s αG hloc (insert (P.pidx i) (chainT P.pidx i))).X 2 →ₗ[FamRing s Fam.b]
      FamRing s Fam.b)
    (hlamR : ∀ i, lamR i ∘ₗ (famCxG P s αG hloc (insert (P.pidx i) (chainT P.pidx i))).d 1 2 rfl
      = 0) :
    CMChainData (famCxG P s αG hloc) (famSwG P s αG hloc) m0 m1 m2 P.pidx P.ps.length where
  st0 := st0
  Fr := famFr P s
  q i := P.ps.getD i 1
  z i := famZ P s αG (P.pidx i, false)
  zi i := famZ P s αG (P.pidx i, true)
  RQ i hi := Classical.choice
    (famStep_retract P h28 hI hs1 αG hloc (chainT P.pidx i) hi (P.hnew i hi))
  zR := zR
  hzR := hzR
  lamR := lamR
  hlamR := hlamR

/-- **(R3 · step 2) The transferred family model** at the full graph support: main's `cmState`
(homotopy transfer of the `C_∅` model along the cones of the family switches) on `famChain`.
The model has the fixed shape `shapeBlock m0 m1 m2 n` (each step adds one rank-two singular
disk pair). Kind: definition. -/
def famState (h28 : Limits.MilneADT_I_2_8) (hI : IwasawaGenerators) {s : ℕ} (hs1 : 0 < s)
    (αG : GKS C.K (P.S₀ s) →* (FamRingA s Fam.b)ˣ) [IsOpenKer αG]
    [Module.Injective (FamRing s Fam.b) (FamRing s Fam.b)] (hloc : Loc2NHyp P s αG)
    (m0 m1 m2 : ℕ) (st0 : CMState m0 m1 m2 (famCxG P s αG hloc ∅) 0)
    (zR : ∀ i, (famCxG P s αG hloc (insert (P.pidx i) (chainT P.pidx i))).X 1)
    (hzR : ∀ i, (famCxG P s αG hloc (insert (P.pidx i) (chainT P.pidx i))).d 1 2 rfl (zR i) = 0)
    (lamR : ∀ i, (famCxG P s αG hloc (insert (P.pidx i) (chainT P.pidx i))).X 2 →ₗ[FamRing s Fam.b]
      FamRing s Fam.b)
    (hlamR : ∀ i, lamR i ∘ₗ (famCxG P s αG hloc (insert (P.pidx i) (chainT P.pidx i))).d 1 2 rfl
      = 0) :
    CMState m0 m1 m2 (famCxG P s αG hloc (chainT P.pidx P.ps.length)) P.ps.length :=
  cmState (famChain P h28 hI hs1 αG hloc m0 m1 m2 st0 zR hzR lamR hlamR) P.ps.length le_rfl

end Retract

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
