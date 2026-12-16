import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.SpecLimit

/-!
# The transport (T), generic part: from the genuine source to the clearing source

Manuscript `diophantine_zq.tex`, Lemma 9.7 and Proposition 9.8 (tex 5394–5425, 5509–5530,
5605–5617).

The clearing source of `ClrInputsV` is `Z.src' = rebaseSource (rebaseSourceR Z.src Z.bases)
Z.smithData.bases`. A comparison of the specialized model of the genuine source `Z.src` is carried
to `Z.src'`, with the same unit and slots, when the two re-basings have alternating determinant one
(`ClrDetNormalized`). So the transport (T) reduces to the comparisons for `Z.src`.

* `constFull` (definition): constant bases as group-ring bases; `rebaseFour_eq_R`,
  `rebaseSource_eq_R` (PROVED): the constant re-basing is the group-ring re-basing by them;
* `ibcTrans` (definition), `rebase_ibcTrans`, `ibcTrans_factor` and the slot lemmas (PROVED): two
  integral basis changes in succession;
* **`ClrDetNormalized`** (definition, a `Prop` on `Z`): the determinant normalization;
* **`transportAt`** (definition): the comparison carried from `src` to the doubly re-based source;
* **`clrTransportE3V_of_src`** (PROVED): (T) for `Z` from the comparisons for `Z.src`.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport

open Matrix Filter
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup signEval sgnChar evK)
open ZInQ.Manuscript ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.ClearingLeaf (ιc)
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.Ms3Clearing
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7E3.Coordinate
open ZInQ.Contrib.OneProof.Ms7Mx.E3
open ZInQ.Contrib.OneProof.Ms2Retained (Ix1 Ix2)
open ZInQ.Manuscript.RC.Wiring (FourFree WData)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (σFull)

/-! ### Constant bases as group-ring bases -/

section Const

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N]

/-- **Constant `ℤ₂` bases as group-ring bases** (block-extended by the identity on `N`).
Definition. -/
def constFull {m0 m1 m2 : ℕ} (P : ConstBases m0 m1 m2) :
    FullBases (MonoidAlgebra Lam (SignGroup b)) m0 m1 m2 N where
  G0 := P.G0.map (ιc b)
  H0 := P.H0.map (ιc b)
  G1 := (blk N P.G1).map (ιc b)
  H1 := (blk N P.H1).map (ιc b)
  G2 := (blk N P.G2).map (ιc b)
  H2 := (blk N P.H2).map (ιc b)
  G3 := P.G3.map (ιc b)
  H3 := P.H3.map (ιc b)
  e0 := by rw [← Matrix.map_mul, P.e0]; exact Matrix.map_one _ (map_zero _) (map_one _)
  e0' := by rw [← Matrix.map_mul, P.e0']; exact Matrix.map_one _ (map_zero _) (map_one _)
  e1 := by
    rw [← Matrix.map_mul, blk_eq_one P.e1]; exact Matrix.map_one _ (map_zero _) (map_one _)
  e1' := by
    rw [← Matrix.map_mul, blk_eq_one P.e1']; exact Matrix.map_one _ (map_zero _) (map_one _)
  e2 := by
    rw [← Matrix.map_mul, blk_eq_one P.e2]; exact Matrix.map_one _ (map_zero _) (map_one _)
  e2' := by
    rw [← Matrix.map_mul, blk_eq_one P.e2']; exact Matrix.map_one _ (map_zero _) (map_one _)
  e3 := by rw [← Matrix.map_mul, P.e3]; exact Matrix.map_one _ (map_zero _) (map_one _)
  e3' := by rw [← Matrix.map_mul, P.e3']; exact Matrix.map_one _ (map_zero _) (map_one _)

/-- The constant re-basing of the four bases is the group-ring re-basing by `constFull`. PROVED. -/
theorem rebaseFour_eq_R {i : ℕ} {Y : ZInQ.Contrib.CloudB3RC53.PairedFunctional.GCx
      (ZInQ.Manuscript.RC.MsFamilySelmer.FamRing i b)} {m0 m1 m2 : ℕ}
    (B : FourFree Y (Fin m0) (Ix1 m0 m1 N) (Ix2 m1 m2 N) (Fin m2)) (P : ConstBases m0 m1 m2) :
    rebaseFour B P = rebaseFourR B (constFull P) := by
  unfold rebaseFour rebaseFourR
  congr 1

/-- **The constant re-basing of a source is the group-ring re-basing by `constFull`.** PROVED. -/
theorem rebaseSource_eq_R (T : HomotopyFamilySource b N) (P : ConstBases T.m0 T.m1 T.m2) :
    rebaseSource T P = rebaseSourceR T (constFull P) := by
  unfold rebaseSource rebaseSourceR
  congr 1
  funext i hi
  rw [rebaseFour_eq_R]

end Const

/-! ### Two integral basis changes in succession -/

section Trans

variable {E O : Type*} [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O]
  {C C2 : BasedCx (FractionRing OO) E O}

/-- **An integral basis change of `C` followed by one of `C2 = C.rebase P₁`** (the degrees of a
re-basing are those of `C`). Definition. -/
def ibcTrans (P1 : IntegralBasisChange C) (P2 : IntegralBasisChange C2)
    (hE : C2.degE = C.degE) (hO : C2.degO = C.degO) : IntegralBasisChange C where
  Pe := P2.Pe * P1.Pe
  Qe := P1.Qe * P2.Qe
  Po := P2.Po * P1.Po
  Qo := P1.Qo * P2.Qo
  hPQe := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc P1.Pe, P1.hPQe, Matrix.one_mul, P2.hPQe]
  hPQo := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc P1.Po, P1.hPQo, Matrix.one_mul, P2.hPQo]
  deg_Pe := ((hE ▸ P2.deg_Pe).mul P1.deg_Pe).of_eq (by ring)
  deg_Qe := (P1.deg_Qe.mul (hE ▸ P2.deg_Qe)).of_eq (by ring)
  deg_Po := ((hO ▸ P2.deg_Po).mul P1.deg_Po).of_eq (by ring)
  deg_Qo := (P1.deg_Qo.mul (hO ▸ P2.deg_Qo)).of_eq (by ring)

theorem rebase_ibcTrans (P1 : IntegralBasisChange C) (P2 : IntegralBasisChange C2)
    (hE : C2.degE = C.degE) (hO : C2.degO = C.degO) (h : C.rebase P1.toField = C2) :
    C.rebase (ibcTrans P1 P2 hE hO).toField = C2.rebase P2.toField :=
  rebase_rebase_of_eq C C2 (C2.rebase P2.toField) P1.toField P2.toField
    (ibcTrans P1 P2 hE hO).toField h rfl Matrix.map_mul Matrix.map_mul Matrix.map_mul
    Matrix.map_mul

theorem ibcTrans_factor (P1 : IntegralBasisChange C) (P2 : IntegralBasisChange C2)
    (hE : C2.degE = C.degE) (hO : C2.degO = C.degO) :
    (ibcTrans P1 P2 hE hO).factor = P1.factor * P2.factor := by
  change (P2.Po * P1.Po).det * (P1.Qe * P2.Qe).det = P1.Po.det * P1.Qe.det * (P2.Po.det * P2.Qe.det)
  rw [det_mul, det_mul]
  ring

theorem ibcTrans_row {c : E} {P1 : IntegralBasisChange C} {P2 : IntegralBasisChange C2}
    {hE : C2.degE = C.degE} {hO : C2.degO = C.degO}
    (h1 : ∀ j, P1.Pe c j = if j = c then 1 else 0) (h2 : ∀ j, P2.Pe c j = if j = c then 1 else 0)
    (h1' : ∀ j, P1.Qe c j = if j = c then 1 else 0)
    (h2' : ∀ j, P2.Qe c j = if j = c then 1 else 0) :
    (∀ j, (ibcTrans P1 P2 hE hO).Pe c j = if j = c then 1 else 0) ∧
      (∀ j, (ibcTrans P1 P2 hE hO).Qe c j = if j = c then 1 else 0) :=
  ⟨fun j => (mul_row_of_unit h2 j).trans (h1 j), fun j => (mul_row_of_unit h1' j).trans (h2' j)⟩

theorem ibcTrans_col {f : O} {P1 : IntegralBasisChange C} {P2 : IntegralBasisChange C2}
    {hE : C2.degE = C.degE} {hO : C2.degO = C.degO}
    (h1 : ∀ i, P1.Po i f = if i = f then 1 else 0) (h2 : ∀ i, P2.Po i f = if i = f then 1 else 0)
    (h1' : ∀ i, P1.Qo i f = if i = f then 1 else 0)
    (h2' : ∀ i, P2.Qo i f = if i = f then 1 else 0) :
    (∀ i, (ibcTrans P1 P2 hE hO).Po i f = if i = f then 1 else 0) ∧
      (∀ i, (ibcTrans P1 P2 hE hO).Qo i f = if i = f then 1 else 0) :=
  ⟨fun i => (mul_col_of_unit h1 i).trans (h2 i), fun i => (mul_col_of_unit h2' i).trans (h1' i)⟩

end Trans

/-! ### The comparison carried to the doubly re-based source -/

section Carry

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N] (src : HomotopyFamilySource b N)
  (W : FullBases (MonoidAlgebra Lam (SignGroup b)) src.m0 src.m1 src.m2 N)
  (P : ConstBases (rebaseSourceR src W).m0 (rebaseSourceR src W).m1 (rebaseSourceR src W).m2)
  (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (x : Addr b)

theorem augS_degE (T : HomotopyFamilySource b N) :
    (augS U hU x T).degE = Sum.elim (fun _ => 0) (fun _ => 2) := rfl

theorem augS_degO (T : HomotopyFamilySource b N) :
    (augS U hU x T).degO = Sum.elim (fun _ => 1) (fun _ => 3) := rfl

/-- The composite specialized basis change of the two re-basings. Definition. -/
abbrev carryBasis : IntegralBasisChange (augS U hU x src) :=
  ibcTrans (specBasis src W U hU x) (specBasis (rebaseSourceR src W) (constFull P) U hU x)
    ((augS_degE U hU x (rebaseSourceR src W)).trans (augS_degE U hU x src).symm)
    ((augS_degO U hU x (rebaseSourceR src W)).trans (augS_degO U hU x src).symm)

theorem carryBasis_rebase :
    (augS U hU x src).rebase (carryBasis src W P U hU x).toField =
      augS U hU x (rebaseSourceR (rebaseSourceR src W) (constFull P)) :=
  (rebase_ibcTrans _ _ _ _ (augS_rebaseR src W U hU x).symm).trans
    (augS_rebaseR (rebaseSourceR src W) (constFull P) U hU x).symm

theorem carryBasis_factor
    (hdet : signEval (O := Lam) (sgnChar x) (altDet W * altDet (constFull (N := N) P)) = 1) :
    (carryBasis src W P U hU x).factor = 1 := by
  refine (ibcTrans_factor _ _ _ _).trans ((congrArg₂ (· * ·) (specBasis_factor src W U hU x)
    (specBasis_factor (rebaseSourceR src W) (constFull P) U hU x)).trans ?_)
  rw [← map_mul]
  exact hdet

/-- Equal sources carry comparisons of their specialized models. Definition. -/
def augCongrSrc {T1 T2 : HomotopyFamilySource b N} (h : T1 = T2)
    {Et Ot : Type} [Fintype Et] [Fintype Ot] [DecidableEq Et] [DecidableEq Ot]
    {Ct : BasedCx (FractionRing OO) Et Ot} {σt : Et ≃ Ot} {ε : Lambdaˣ} {cT : Et} {fT : Ot}
    (B : AugmentedBasisComparison (augS U hU x T1) Ct (σFull T1.m0 T1.m1 T1.m2 N) σt ε
      (Sum.inl (Sum.inr ())) cT (Sum.inr (Sum.inr ())) fT) :
    AugmentedBasisComparison (augS U hU x T2) Ct (σFull T2.m0 T2.m1 T2.m2 N) σt ε
      (Sum.inl (Sum.inr ())) cT (Sum.inr (Sum.inr ())) fT := by
  subst h
  exact B

/-- **The comparison carried from the genuine source to the doubly re-based source**, with the
same target, unit and slots. Definition. -/
def transportAt
    (hdet : signEval (O := Lam) (sgnChar x) (altDet W * altDet (constFull (N := N) P)) = 1)
    {Et Ot : Type} [Fintype Et] [Fintype Ot] [DecidableEq Et] [DecidableEq Ot]
    {Ct : BasedCx (FractionRing OO) Et Ot} {σt : Et ≃ Ot} {ε : Lambdaˣ} {cT : Et} {fT : Ot}
    (B : AugmentedBasisComparison (augS U hU x src) Ct (σFull src.m0 src.m1 src.m2 N) σt ε
      (Sum.inl (Sum.inr ())) cT (Sum.inr (Sum.inr ())) fT) :
    AugmentedBasisComparison (augS U hU x (rebaseSource (rebaseSourceR src W) P)) Ct
      (σFull src.m0 src.m1 src.m2 N) σt ε
      (Sum.inl (Sum.inr ())) cT (Sum.inr (Sum.inr ())) fT := by
  have hrow := ibcTrans_row (hE := (augS_degE U hU x (rebaseSourceR src W)).trans
      (augS_degE U hU x src).symm)
    (hO := (augS_degO U hU x (rebaseSourceR src W)).trans (augS_degO U hU x src).symm)
    (specBasis_classPe src W U hU x)
    (specBasis_classPe (rebaseSourceR src W) (constFull P) U hU x)
    (specBasis_classQe src W U hU x)
    (specBasis_classQe (rebaseSourceR src W) (constFull P) U hU x)
  have hcol := ibcTrans_col (hE := (augS_degE U hU x (rebaseSourceR src W)).trans
      (augS_degE U hU x src).symm)
    (hO := (augS_degO U hU x (rebaseSourceR src W)).trans (augS_degO U hU x src).symm)
    (specBasis_funPo src W U hU x)
    (specBasis_funPo (rebaseSourceR src W) (constFull P) U hU x)
    (specBasis_funQo src W U hU x)
    (specBasis_funQo (rebaseSourceR src W) (constFull P) U hU x)
  have B1 := AugmentedBasisComparison.ofRebase B (carryBasis src W P U hU x)
    (carryBasis_factor src W P U hU x hdet) hrow.1 hrow.2 hcol.1 hcol.2
  rw [carryBasis_rebase] at B1
  exact augCongrSrc U hU x (rebaseSource_eq_R (rebaseSourceR src W) P).symm B1

end Carry

/-! ### The transport (T) from the comparisons for the genuine source -/

section Clr

attribute [local instance] ms3Fintype ms3DecEq

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}
  {pkg : GenuineSelmerPackageV W} {Co Ce : ℤ} {F : Family} {hF : W.FinalFamilyAt Co Ce F}

/-- **The determinant normalization of the clearing source**: the (S1′) bases and the Smith bases
have alternating determinant one (`altDet`), in the group ring. Definition (a `Prop`). -/
def ClrDetNormalized (Z : ClrSourceE3V pkg hF) : Prop :=
  altDet Z.bases * altDet (constFull (N := Fin 2 × Ms6NV pkg hF Z.S) Z.smithData.bases) = 1

/-- **The pointwise normalization** (weaker, and all the transport uses): at every address the
specialized alternating determinant is one. Definition (a `Prop`). -/
def ClrDetNormalizedAt (Z : ClrSourceE3V pkg hF) : Prop :=
  ∀ x : Addr F.b, signEval (O := Lam) (sgnChar x)
    (altDet Z.bases * altDet (constFull (N := Fin 2 × Ms6NV pkg hF Z.S) Z.smithData.bases)) = 1

/-- The group-ring normalization implies the pointwise one. PROVED. -/
theorem ClrDetNormalized.at {Z : ClrSourceE3V pkg hF} (h : ClrDetNormalized Z) :
    ClrDetNormalizedAt Z := fun x => by
  rw [show altDet Z.bases * altDet (constFull (N := Fin 2 × Ms6NV pkg hF Z.S)
    Z.smithData.bases) = 1 from h, map_one]

/-- **(T) from the comparisons for the genuine source** (pointwise normalization). PROVED. -/
theorem clrTransportE3V_of_srcAt (Z : ClrSourceE3V pkg hF) {dK hK cE tK : ℕ}
    (hdet : ClrDetNormalizedAt Z)
    (hcore : ∀ hb : ClrBudgetE3V Z dK hK cE tK, E3Gap_coordinateSourceV pkg hF Z.src
      (coreOfFamilyLimit Z.support' Z.smith' hb).toIdentification.B.Δ) :
    ClrTransportE3V Z dK hK cE tK := by
  intro hb hadm hh _ x hΔ
  have hB := hcore hb hadm hh Z.hX x hΔ
  revert hB
  generalize (pkg.fam Co Ce F hF).addr x = A
  cases A with
  | chain A hne =>
    rintro ⟨B⟩
    exact ⟨transportAt Z.src Z.bases Z.smithData.bases _ _ x (hdet x) B⟩
  | noChain V =>
    rintro ⟨E⟩
    exact ⟨⟨E.Lold, transportAt Z.src Z.bases Z.smithData.bases _ _ x (hdet x) E.B⟩⟩

/-- **(T) from the comparisons for the genuine source**: for a normalized clearing source, the
coordinate transport of the re-based source follows from the source-basis comparisons of the
genuine source `Z.src` (same addresses, targets, units and slots). PROVED. -/
theorem clrTransportE3V_of_src (Z : ClrSourceE3V pkg hF) {dK hK cE tK : ℕ}
    (hdet : ClrDetNormalized Z)
    (hcore : ∀ hb : ClrBudgetE3V Z dK hK cE tK, E3Gap_coordinateSourceV pkg hF Z.src
      (coreOfFamilyLimit Z.support' Z.smith' hb).toIdentification.B.Δ) :
    ClrTransportE3V Z dK hK cE tK :=
  clrTransportE3V_of_srcAt Z hdet.at hcore

end Clr

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport
