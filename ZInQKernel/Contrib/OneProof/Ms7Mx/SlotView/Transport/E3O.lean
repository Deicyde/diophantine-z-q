import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.TransportO
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.BridgeFrac

/-!
# Option A, A3: the `𝒪`-integral coordinate source, the clearing inputs and their transport

Manuscript `diophantine_zq.tex`, Lemma 8.10 (tex 4142–4224), Lemma 9.7 and Proposition 9.8
(tex 5394–5425, 5509–5530; the comparison tex 4183–4194, 5509–5516, 5605–5617).

The text clears over `S = 𝒪[G]`. The coordinate is unchanged (`specCoordO_eq_specCoord`); what
changes is that the comparison bases are `𝒪`-integral (`AugmentedBasisComparisonA` at
`algebraMap 𝒪 (Frac 𝒪)`), and that at a no-chain view the end is the view's own limit model
augmented by its class and its limit functional read in `Frac 𝒪` (`KHat ≃ Frac 𝒪`, d1's A1): no
`Frac Λ` representative of the functional is part of the comparison.

* `fcMap_aug`, `fcMap_toBased`, **`kmCoord_fcMap_field`** (PROVED): the coordinate under a map of
  fields;
* `lamFO`, `lamFO_closed`, **`endBasedVO`** (definitions; PROVED), **`HomotopySourceBasisIdentificationVO`**
  (definition), **`endBasedVO_torsion`**, **`specCoord_of_homotopySourceBasisVO`** (PROVED);
* **`HomotopySourceBasisIdentificationO`** (main's end at a chain, `𝒪`-integral bases),
  **`specCoord_of_homotopySourceBasisO`** (PROVED);
* **`E3Gap_coordinateSourceO`** (definition), **`gapCoordinate_of_homotopySourceO`** (PROVED);
* `ClrTransportE3O`, **`ClearingInputsE3O`** (definitions), `stageFixedO` (definition),
  **`clearingLeafE3V_of_inputsO`** (PROVED);
* **`clrTransportE3O_of_srcAt`** (PROVED): (T) for the `𝒪`-comparisons.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport

open NumberField IsDedekindDomain Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Rings (iotaO iotaO_algebraMap exists_height_one_ne_two)
open ZInQ.Manuscript.RC.Determinant (Lam OO evK sgnChar uK signEval SignGroup)
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.Ms3Clearing
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7E3.Coordinate
open ZInQ.Contrib.OneProof.Ms7Mx.E3
open ZInQ.Contrib.OneProof.MsProp96 (fcMap fcMap_hz fcMap_hlam kmCoord_congr')
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr (kHatEquivFracOO kHatEquivFracOO_algebraMapLambda
  kHatEquivFracOO_fracLambda)

/-! ### The coordinate under a map of fields -/

section KmMap

variable {K L : Type} [Field K] [Field L] (f : K →+* L) {ι0 ι1 ι2 ι3 : Type} [Fintype ι0]
  [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2]
  [DecidableEq ι3] (C : FourCx K ι0 ι1 ι2 ι3) (z : ι1 → K) (l : ι2 → K) (hz : C.d1 *ᵥ z = 0)
  (hl : l ᵥ* C.d1 = 0)

omit [Fintype ι0] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2]
  [DecidableEq ι3] in
theorem fcMap_aug : fcMap (C.aug z l hz hl) f =
    (fcMap C f).aug (f ∘ z) (f ∘ l) (fcMap_hz C f hz) (fcMap_hlam C f hl) := by
  apply ZInQ.Manuscript.RC.Wiring.fourCx_eq_of
  · ext i j
    rcases j with j | j <;> rfl
  · rfl
  · ext i j
    rcases i with i | i <;> rfl

omit [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
theorem fcMap_toBased : (fcMap C f).toBased = basedMap C.toBased f := by
  apply BasedCx.ext'
  · rfl
  · rfl
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      first | rfl | simp [FourCx.toBased, basedMap, fcMap]
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      first | rfl | simp [FourCx.toBased, basedMap, fcMap]

/-- **The Knudsen–Mumford coordinate under a map of fields.** PROVED. -/
theorem kmCoord_fcMap_field (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit)) :
    kmCoord (fcMap C f) (f ∘ z) (f ∘ l) (fcMap_hz C f hz) (fcMap_hlam C f hl) σ =
      f (kmCoord C z l hz hl σ) := by
  unfold kmCoord
  rw [map_neg, ← torsion_basedMap_field, ← fcMap_toBased, fcMap_aug]

end KmMap

/-! ### The no-chain end over `Frac 𝒪` -/

section ViewO

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}
  {N : Type} [Fintype N] [DecidableEq N]

theorem kHat_algebraMap (a : Lambda) :
    kHatEquivFracOO (algebraMap Lambda KHat a) = algebraMap Lambda (FractionRing OO) a := by
  rw [kHatEquivFracOO_algebraMapLambda, IsScalarTower.algebraMap_apply Lambda OO (FractionRing OO) a]
  rfl

/-- The view's limit functional read in `Frac 𝒪` (A1). Definition. -/
def lamFO (V : View C D F x U hU) : cD2 V.m1 V.m2 0 → FractionRing OO :=
  fun b => kHatEquivFracOO (V.start.lam.lam b)

theorem lamFO_closed (V : View C D F x U hU) :
    lamFO V ᵥ* (fcMap V.X (algebraMap Lambda (FractionRing OO))).d1 = 0 := by
  have e1 : (fcMap V.X (algebraMap Lambda (FractionRing OO))).d1 =
      (V.X.d1.map (algebraMap Lambda KHat)).map (kHatEquivFracOO : KHat →+* FractionRing OO) := by
    ext i j
    exact (kHat_algebraMap _).symm
  rw [e1]
  funext j
  have h := congrArg (kHatEquivFracOO : KHat →+* FractionRing OO) (congrFun V.start.lam.closed j)
  rw [Pi.zero_apply, map_zero, RingHom.map_vecMul] at h
  rw [Pi.zero_apply]
  exact h

/-- **The view's end over `Frac 𝒪`**: its limit model with its class and its limit functional
read in `Frac 𝒪`. Definition. -/
def endBasedVO (V : View C D F x U hU) :
    BasedCx (FractionRing OO) ((Fin V.m0 ⊕ Unit) ⊕ cD2 V.m1 V.m2 0)
      (cD1 V.m0 V.m1 0 ⊕ (Fin V.m2 ⊕ Unit)) :=
  ((fcMap V.X (algebraMap Lambda (FractionRing OO))).aug
    (algebraMap Lambda (FractionRing OO) ∘ V.start.z) (lamFO V)
    (fcMap_hz V.X _ V.start.hz) (lamFO_closed V)).toBased

/-- **The `𝒪`-integral source-basis comparison at a view** (unit `1`, tex 4150–4152).
Definition (data). -/
def HomotopySourceBasisIdentificationVO (src : HomotopyFamilySource F.b N)
    (V : View C D F x U hU) : Type :=
  AugmentedBasisComparisonA (algebraMap OO (FractionRing OO)) (modelBased src.models U hU x)
    (endBasedVO V) (modelOrientation src.models) (σV V.m0 V.m1 V.m2) 1
    (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr ())) (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ()))

/-- **The view's end over `Frac 𝒪` computes the view's coordinate** (a generic representative
exists at a height-one prime `≠ (2)`, and differs from the functional by a coboundary). PROVED. -/
theorem endBasedVO_torsion (V : View C D F x U hU) :
    -torsion (endBasedVO V) (σV V.m0 V.m1 V.m2) = iotaO V.uPrim := by
  obtain ⟨P, hPp, hP1, hP2⟩ := exists_height_one_ne_two
  have := hPp
  obtain ⟨v, hv⟩ := V.start.exists_genRep P hP1 hP2
  obtain ⟨ν, hν⟩ := hv.2
  have hi : ∀ a : Lambda, iotaO (algebraMap Lambda (FractionRing Lambda) a) =
      algebraMap Lambda (FractionRing OO) a := by
    intro a
    rw [iotaO_algebraMap]
    exact (IsScalarTower.algebraMap_apply Lambda OO (FractionRing OO) a).symm
  have hC : fcMap V.X (algebraMap Lambda (FractionRing OO)) =
      fcMap (fcMap V.X (algebraMap Lambda (FractionRing Lambda))) iotaO := by
    apply ZInQ.Manuscript.RC.Wiring.fourCx_eq_of <;> (ext i j; exact (hi _).symm)
  have hz : algebraMap Lambda (FractionRing OO) ∘ V.start.z =
      iotaO ∘ (algebraMap Lambda (FractionRing Lambda) ∘ V.start.z) := by
    funext b
    exact (hi _).symm
  have hcob : lamFO V + (fun c => kHatEquivFracOO (ν c)) ᵥ*
      (fcMap V.X (algebraMap Lambda (FractionRing OO))).d2 = iotaO ∘ v := by
    have e2 : (fcMap V.X (algebraMap Lambda (FractionRing OO))).d2 =
        (V.X.d2.map (algebraMap Lambda KHat)).map
          (kHatEquivFracOO : KHat →+* FractionRing OO) := by
      ext i j
      exact (kHat_algebraMap _).symm
    rw [e2]
    funext b
    have h := congrArg (kHatEquivFracOO : KHat →+* FractionRing OO) (congrFun hν b)
    simp only [Function.comp_apply, Pi.add_apply, map_add, RingHom.map_vecMul] at h
    rw [Pi.add_apply, Function.comp_apply, ← kHatEquivFracOO_fracLambda]
    exact h.symm
  rw [View.uPrim, V.start.uprim_eq _ hv]
  refine Eq.trans ?_ (kmCoord_fcMap_field iotaO
    (fcMap V.X (algebraMap Lambda (FractionRing Lambda))) _ v _ hv.1 _)
  change kmCoord (fcMap V.X (algebraMap Lambda (FractionRing OO)))
    (algebraMap Lambda (FractionRing OO) ∘ V.start.z) (lamFO V) _ (lamFO_closed V) _ = _
  have hdom : IsDomain (FractionRing OO) := Field.isDomain
  rw [← ZInQ.Manuscript.RC.Wiring.KmIdent.kmCoord_add_boundary_functional _ _ _ _
    (lamFO_closed V) (fun c => kHatEquivFracOO (ν c))]
  exact kmCoord_congr' hC hz hcob _ _ _ _ _

/-- **The `𝒪`-comparison gives the view's coordinate.** PROVED. -/
theorem specCoord_of_homotopySourceBasisVO (src : HomotopyFamilySource F.b N)
    (V : View C D F x U hU) (B : HomotopySourceBasisIdentificationVO src V) :
    specCoord src.models U hU x = iotaO V.uPrim := by
  calc
    _ = -torsion (modelBased src.models U hU x) (modelOrientation src.models) := rfl
    _ = -torsion (endBasedVO V) (σV V.m0 V.m1 V.m2) := by
      rw [B.toStableBasisComparisonA.torsion_eq, Units.val_one, map_one, one_mul]
    _ = iotaO V.uPrim := endBasedVO_torsion V

/-- **Main's end at a chain address with `𝒪`-integral bases.** Definition (data). -/
def HomotopySourceBasisIdentificationO (src : HomotopyFamilySource F.b N)
    (L : CommonCoordinateLimitSTE C D F x U hU) : Type :=
  AugmentedBasisComparisonA (algebraMap OO (FractionRing OO)) (modelBased src.models U hU x)
    (endBased L) (modelOrientation src.models) (endOrientation L)
    (Units.map (algebraMap Lambda OO).toMonoidHom (retainedUnit L))
    (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr ())) (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ()))

/-- **The `𝒪`-comparison at a chain gives main's unit-normalized end value.** PROVED. -/
theorem specCoord_of_homotopySourceBasisO (src : HomotopyFamilySource F.b N)
    (L : CommonCoordinateLimitSTE C D F x U hU) (B : HomotopySourceBasisIdentificationO src L) :
    specCoord src.models U hU x = iotaO (normalizedEnd L) := by
  have hi : ∀ a : Lambda, iotaO (lamToF a) = algebraMap Lambda (FractionRing OO) a := by
    intro a
    rw [iotaO_algebraMap]
    exact (IsScalarTower.algebraMap_apply Lambda OO (FractionRing OO) a).symm
  have hu : algebraMap OO (FractionRing OO)
      ((Units.map (algebraMap Lambda OO).toMonoidHom (retainedUnit L) : OOˣ) : OO) =
      algebraMap Lambda (FractionRing OO) (retainedUnit L : Lambda) :=
    (IsScalarTower.algebraMap_apply Lambda OO (FractionRing OO) _).symm
  calc
    _ = -torsion (modelBased src.models U hU x) (modelOrientation src.models) := rfl
    _ = algebraMap Lambda (FractionRing OO) (retainedUnit L : Lambda) *
        (-torsion (endBased L) (endOrientation L)) := by
      rw [B.toStableBasisComparisonA.torsion_eq, hu]
      ring
    _ = iotaO (normalizedEnd L) := by
      rw [← endBased_torsion L]
      unfold normalizedEnd
      rw [map_mul, hi]

end ViewO

/-! ### The coordinate source over the package with views -/

section PackageO

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} (pkg : GenuineSelmerPackageV W)
  {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F)
  {N : Type} [Fintype N] [DecidableEq N]
  (src : HomotopyFamilySource F.b N)
  (Δ : MonoidAlgebra OO (SignGroup F.b))

/-- **The guarded `𝒪`-integral source-comparison leaf** (as `E3Gap_coordinateSourceV`, with the
comparison bases `𝒪`-integral and the no-chain end read in `Frac 𝒪`). Definition. -/
def E3Gap_coordinateSourceO : Prop :=
  Adm ℓ → W.toRCData.hstar ≠ 0 →
    E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src →
    ∀ x : Addr F.b, evK (sgnChar x) Δ ≠ 0 →
      match (pkg.fam Co Ce F hF).addr x with
      | .chain A hne => Nonempty (HomotopySourceBasisIdentificationO src
          (AddrSlot.chain A hne).toLimitSTE)
      | .noChain V => Nonempty (HomotopySourceBasisIdentificationVO src V)

/-- **The `𝒪`-leaf gives the coordinate gap** (the conclusion of
`gapCoordinate_of_homotopySourceV`, unchanged). PROVED. -/
theorem gapCoordinate_of_homotopySourceO (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0)
    (hX : E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src)
    (hB : E3Gap_coordinateSourceO pkg hF src Δ) :
    Ms3Gap_coordinate W.toRCData F (etaOf F (vqG ℓ F)) Δ
      (specCoord src.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU) := by
  intro e g hrep x hx
  have hB' := hB hadm hh hX x hx
  generalize (pkg.fam Co Ce F hF).addr x = A at hB'
  cases A with
  | chain A hne =>
    obtain ⟨B⟩ := hB'
    rw [specCoord_of_homotopySourceBasisO src ((AddrSlot.chain A hne).toLimitSTE) B]
    exact represented_eq_eta_normalizedEnd ((AddrSlot.chain A hne).toLimitSTE) hrep
  | noChain V =>
    obtain ⟨B⟩ := hB'
    rw [specCoord_of_homotopySourceBasisVO src V B]
    have hodd : ∀ q ∈ F.Q, Odd q := fun q hq =>
      (V.hprime q hq).1.odd_of_ne_two (V.hprime q hq).2
    rw [← iotaO_representedFraction, (representedFraction_isTExpansion hrep x).unique_left
      V.htilde, V.uTilde_eq, evK_etaOf_vqG ℓ F hodd x,
      ZInQ.Contrib.OneProof.Ms5Final.etaF_eq_one_of_unusedAt_eq_empty V.hU0, map_one, one_mul]

end PackageO

/-! ### The clearing inputs over `𝒪` and their transport -/

section ClrO

attribute [local instance] ms3Fintype ms3DecEq

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
  {pkg : GenuineSelmerPackageV W} {Co Ce : ℤ} {F : Family} {hF : W.FinalFamilyAt Co Ce F}

/-- **(T) over `𝒪`**: the `𝒪`-integral coordinate source of the re-based source. Definition. -/
def ClrTransportE3O (Z : ClrSourceE3V pkg hF) (dK hK cE tK : ℕ) : Prop :=
  ∀ hb : ClrBudgetE3V Z dK hK cE tK,
    E3Gap_coordinateSourceO pkg hF Z.src'
      (coreOfFamilyLimit Z.support' Z.smith' hb).toIdentification.B.Δ

variable (pkg) in
/-- **The clearing inputs over `𝒪`** (as `ClearingInputsE3V`, with (T) over `𝒪`). Definition. -/
def ClearingInputsE3O (cE dK hK tK : ℕ) : Prop :=
  ∀ (Co Ce : ℤ) (F : Family) (hF : W.FinalFamilyAt Co Ce F),
    ∃ Z : ClrSourceE3V pkg hF, ClrBudgetSrcE3V Z dK hK cE tK ∧ ClrTransportE3O Z dK hK cE tK

/-- The stage from a seed and the `𝒪`-leaf. Definition. -/
def stageFixedO {dK hK cE tK : ℕ} (X : StageSeedE3V pkg hF dK hK cE tK)
    (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0) (hB : E3Gap_coordinateSourceO pkg hF X.src X.Δ) :
    StageFixedE3V pkg hF dK hK cE tK where
  toStageSeedE3V := X
  hco := gapCoordinate_of_homotopySourceO pkg hF X.src X.Δ hadm hh X.hX hB

/-- **The `𝒪`-clearing inputs give the clearing leaf.** PROVED. -/
theorem clearingLeafE3V_of_inputsO {cE dK hK tK : ℕ} (H : ClearingInputsE3O pkg cE dK hK tK)
    (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0) : ClearingLeafE3V pkg cE := by
  refine ⟨dK, hK, tK, fun Co Ce F hF => ?_⟩
  obtain ⟨Z, hb, hT⟩ := H Co Ce F hF
  exact ⟨stageFixedO (Z.seed ((clrBudgetE3V_iff Z).mpr hb)) hadm hh (hT _)⟩

/-- **(T) over `𝒪` from the `𝒪`-comparisons for the genuine source** (pointwise
normalization). PROVED. -/
theorem clrTransportE3O_of_srcAt (Z : ClrSourceE3V pkg hF) {dK hK cE tK : ℕ}
    (hdet : ClrDetNormalizedAt Z)
    (hcore : ∀ hb : ClrBudgetE3V Z dK hK cE tK, E3Gap_coordinateSourceO pkg hF Z.src
      (coreOfFamilyLimit Z.support' Z.smith' hb).toIdentification.B.Δ) :
    ClrTransportE3O Z dK hK cE tK := by
  intro hb hadm hh _ x hΔ
  have hB := hcore hb hadm hh Z.hX x hΔ
  revert hB
  generalize (pkg.fam Co Ce F hF).addr x = A
  cases A with
  | chain A hne =>
    rintro ⟨B⟩
    exact ⟨transportAtO Z.src Z.bases Z.smithData.bases _ _ x (hdet x) B⟩
  | noChain V =>
    rintro ⟨B⟩
    exact ⟨transportAtO Z.src Z.bases Z.smithData.bases _ _ x (hdet x) B⟩

end ClrO

/-! ### The construction route over `𝒪` (drop-in for the headline's consumer chain) -/

section ConstrO

attribute [local instance] ms3Fintype ms3DecEq

variable {ℓ : ℕ} {W : WData ℓ}

/-- **The construction leaf over `𝒪`** (as `ClearingConstructionLeafE3V`, with the `𝒪`-coordinate
source). Definition. -/
def ClearingConstructionLeafE3O [(Ecurve ℓ).IsElliptic] (pkg : GenuineSelmerPackageV W)
    (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family,
    ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    ∃ X : StageSeedE3V pkg hF dK hK cE tK,
      E3Gap_coordinateSourceO pkg hF X.src X.Δ

/-- The `𝒪`-construction gives the clearing leaf. PROVED. -/
theorem ClearingConstructionLeafE3O.toLeaf [(Ecurve ℓ).IsElliptic]
    {pkg : GenuineSelmerPackageV W} {cE : ℕ}
    (h : ClearingConstructionLeafE3O pkg cE) (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0) :
    ClearingLeafE3V pkg cE := by
  obtain ⟨dK, hK, tK, H⟩ := h
  refine ⟨dK, hK, tK, fun Co Ce F hF => ?_⟩
  obtain ⟨X, hB⟩ := H Co Ce F hF
  exact ⟨stageFixedO X hadm hh hB⟩

/-- The clearing target from the `𝒪`-construction and height-one regularity. PROVED. -/
theorem ClearingConstructionLeafE3O.toTarget [(Ecurve ℓ).IsElliptic]
    {pkg : GenuineSelmerPackageV W} {cE : ℕ}
    (h : ClearingConstructionLeafE3O pkg cE) (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0)
    (h1 : HeightOneTarget W.toRCData) : ClearingTarget W.toRCData :=
  (h.toLeaf hadm hh).toTarget h1

/-- **The `𝒪`-clearing inputs give the `𝒪`-construction leaf** (as
`clearingConstructionLeafE3V_of_inputs`). PROVED. -/
theorem clearingConstructionLeafE3O_of_inputs [(Ecurve ℓ).IsElliptic]
    {pkg : GenuineSelmerPackageV W} {cE dK hK tK : ℕ}
    (H : ClearingInputsE3O pkg cE dK hK tK) : ClearingConstructionLeafE3O pkg cE :=
  ⟨dK, hK, tK, fun Co Ce F hF => by
    obtain ⟨Z, hb, hT⟩ := H Co Ce F hF
    exact ⟨Z.seed ((clrBudgetE3V_iff Z).mpr hb), hT _⟩⟩

variable (ℓ W) in
/-- The guarded `𝒪`-construction predicate for the generic assembly (as `ClrConstructionE3V`).
Definition. -/
def ClrConstructionE3O : Prop :=
  ∃ _ : Adm ℓ, ∃ _ : W.toRCData.hstar ≠ 0, ∃ _ : (Ecurve ℓ).IsElliptic,
    ∃ (pkg : GenuineSelmerPackageV W) (cE : ℕ), ClearingConstructionLeafE3O pkg cE

/-- **The `𝒪`-construction callback** has the consumed type (as
`constructionClearingCallbackV`). PROVED. -/
theorem constructionClearingCallbackO : ClearingCallback ClrConstructionE3O := by
  intro ℓ W h h1
  obtain ⟨hadm, hh, _, pkg, cE, hc⟩ := h
  exact hc.toTarget hadm hh h1

end ConstrO

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport
