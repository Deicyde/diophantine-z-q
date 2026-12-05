import ZInQKernel.Contrib.OneProof.Ms7E3.Coordinate.Comparison

/-!
# Option A, A2: the basis comparison with integral bases over a general coefficient ring

Manuscript `diophantine_zq.tex`, lines 4183–4194, 5509–5516, 5605–5617 (the clearing over
`S = 𝒪[G]`).

The tree's `IntegralBasisChange`, `StableBasisComparison` and `AugmentedBasisComparison`
(`Ms7E3.Coordinate`) have `Λ`-integral bases and a `Λ`-unit. The text clears over `𝒪`. These are
copies over any domain `A` with a ring hom `φ : A →+* K` into a field, with the same proofs:
the `𝒪`-forms are `A = 𝒪`, `φ = algebraMap 𝒪 (Frac 𝒪)`.

* `IntegralBasisChangeA`, `StableBasisComparisonA`, `AugmentedBasisComparisonA` (definitions);
* **`StableBasisComparisonA.torsion_eq`** (PROVED): `torsion Cs = φ ε · torsion Ct`;
* `StableBasisComparisonA.refl`, `AugmentedBasisComparisonA.refl` (definitions; non-vacuity).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport

open Matrix
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (torsion_reindex')
open ZInQ.Contrib.OneProof.Ms7E3.Coordinate

section Generic

variable {A K : Type*} [CommRing A] [Field K]
  {E O : Type*} [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O]

/-- An `A`-integral graded basis change of a based complex over `K`, with its integral inverse
(`φ` is the coefficient map used to read it over `K`). Definition (data). -/
@[nolint unusedArguments]
structure IntegralBasisChangeA (φ : A →+* K) (C : BasedCx K E O) where
  Pe : Matrix E E A
  Qe : Matrix E E A
  Po : Matrix O O A
  Qo : Matrix O O A
  hPQe : Pe * Qe = 1
  hPQo : Po * Qo = 1
  deg_Pe : HasDeg Pe C.degE C.degE 0
  deg_Qe : HasDeg Qe C.degE C.degE 0
  deg_Po : HasDeg Po C.degO C.degO 0
  deg_Qo : HasDeg Qo C.degO C.degO 0

namespace IntegralBasisChangeA

variable {φ : A →+* K} {C : BasedCx K E O} (P : IntegralBasisChangeA φ C)

/-- The same basis change over `K`. Definition. -/
def toField : GradedBasisChange C where
  Pe := P.Pe.map φ
  Qe := P.Qe.map φ
  Po := P.Po.map φ
  Qo := P.Qo.map φ
  hPQe := by rw [← Matrix.map_mul, P.hPQe]; exact Matrix.map_one _ (map_zero _) (map_one _)
  hPQo := by rw [← Matrix.map_mul, P.hPQo]; exact Matrix.map_one _ (map_zero _) (map_one _)
  deg_Pe i j hij := P.deg_Pe i j (fun h0 => hij (by simp [h0]))
  deg_Qe i j hij := P.deg_Qe i j (fun h0 => hij (by simp [h0]))
  deg_Po i j hij := P.deg_Po i j (fun h0 => hij (by simp [h0]))
  deg_Qo i j hij := P.deg_Qo i j (fun h0 => hij (by simp [h0]))

/-- The multiplier. -/
def factor : A := P.Po.det * P.Qe.det

theorem factor_isUnit : IsUnit P.factor := by
  have ho : IsUnit P.Po.det := IsUnit.of_mul_eq_one P.Qo.det (by
    rw [← Matrix.det_mul, P.hPQo, Matrix.det_one])
  have he : IsUnit P.Qe.det := IsUnit.of_mul_eq_one P.Pe.det (by
    rw [← Matrix.det_mul, mul_eq_one_comm.mp P.hPQe, Matrix.det_one])
  exact ho.mul he

theorem factor_toField : P.toField.Po.det * P.toField.Qe.det = φ P.factor := by
  change (P.Po.map φ).det * (P.Qe.map φ).det = _
  rw [factor, map_mul, RingHom.map_det, RingHom.map_det]
  rfl

/-- The identity basis change. -/
def identity (φ : A →+* K) (C : BasedCx K E O) : IntegralBasisChangeA φ C where
  Pe := 1
  Qe := 1
  Po := 1
  Qo := 1
  hPQe := Matrix.one_mul 1
  hPQo := Matrix.one_mul 1
  deg_Pe := hasDeg_one C.degE
  deg_Qe := hasDeg_one C.degE
  deg_Po := hasDeg_one C.degO
  deg_Qo := hasDeg_one C.degO

theorem rebase_identity (φ : A →+* K) (C : BasedCx K E O) :
    C.rebase (identity φ C).toField = C := by
  refine BasedCx.ext' (C := C.rebase (identity φ C).toField) (C' := C) rfl rfl ?_ ?_
  · change ((1 : Matrix O O A).map φ : Matrix O O K) * C.dOE * ((1 : Matrix E E A).map φ) = C.dOE
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.one_mul, Matrix.mul_one]
  · change ((1 : Matrix E E A).map φ : Matrix E E K) * C.dEO * ((1 : Matrix O O A).map φ) = C.dEO
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.one_mul, Matrix.mul_one]

end IntegralBasisChangeA

variable [IsDomain A]

variable {Es Os Et Ot : Type*} [Fintype Es] [Fintype Os] [Fintype Et] [Fintype Ot]
  [DecidableEq Es] [DecidableEq Os] [DecidableEq Et] [DecidableEq Ot]

/-- **The stable basis comparison with `A`-integral bases and unit disks** (the tree's
`StableBasisComparison` with `Λ` replaced by `A`). Definition (data). -/
structure StableBasisComparisonA (φ : A →+* K) (Cs : BasedCx K Es Os) (Ct : BasedCx K Et Ot)
    (σs : Es ≃ Os) (σt : Et ≃ Ot) (ε : Aˣ) where
  ns : ℕ
  nt : ℕ
  disksS : BasedCx A (Fin ns) (Fin ns)
  disksT : BasedCx A (Fin nt) (Fin nt)
  contrS : Contraction disksS
  contrT : Contraction disksT
  orientS : Fin ns ≃ Fin ns
  orientT : Fin nt ≃ Fin nt
  eE : (Es ⊕ Fin ns) ≃ (Et ⊕ Fin nt)
  eO : (Os ⊕ Fin ns) ≃ (Ot ⊕ Fin nt)
  bases : IntegralBasisChangeA φ ((Cs.sum (basedMap disksS φ)).reindex eE eO)
  hcomplex : ((Cs.sum (basedMap disksS φ)).reindex eE eO).rebase bases.toField =
    Ct.sum (basedMap disksT φ)
  horient : eE.symm.trans ((σs.sumCongr orientS).trans eO) = σt.sumCongr orientT
  hfactor : bases.factor * (ε : A) * torsion disksS orientS = torsion disksT orientT

namespace StableBasisComparisonA

/-- **Cancel the nonzero determinant factors in a field** (the tree's
`cancelDeterminantFactor`, reproved with field inverses only, so that no `IsDomain` /
`NoZeroDivisors` instance search is made). PROVED. -/
theorem cancelDetFactorF {K : Type*} [Field K] {p e s t v w : K}
    (hp : p ≠ 0) (hs : s ≠ 0) (hb : w * t = p * (v * s)) (hf : t = p * e * s) :
    v = e * w := by
  have h1 : (p * s) * v = (p * s) * (e * w) := by
    rw [hf] at hb
    linear_combination -hb
  calc v = (p⁻¹ * p) * (s⁻¹ * s) * v := by
        rw [inv_mul_cancel₀ hp, inv_mul_cancel₀ hs, one_mul, one_mul]
    _ = (p⁻¹ * s⁻¹) * ((p * s) * v) := by ring
    _ = (p⁻¹ * s⁻¹) * ((p * s) * (e * w)) := by rw [h1]
    _ = (p⁻¹ * p) * (s⁻¹ * s) * (e * w) := by ring
    _ = e * w := by rw [inv_mul_cancel₀ hp, inv_mul_cancel₀ hs, one_mul, one_mul]

variable {φ : A →+* K} {Cs : BasedCx K Es Os} {Ct : BasedCx K Et Ot} {σs : Es ≃ Os}
  {σt : Et ≃ Ot} {ε : Aˣ}

theorem source_torsion (B : StableBasisComparisonA φ Cs Ct σs σt ε) :
    torsion ((Cs.sum (basedMap B.disksS φ)).reindex B.eE B.eO) (σt.sumCongr B.orientT) =
      torsion Cs σs * φ (torsion B.disksS B.orientS) := by
  have hsSum : torsion (Cs.sum (basedMap B.disksS φ)) (σs.sumCongr B.orientS) =
      torsion Cs σs * φ (torsion B.disksS B.orientS) :=
    (torsion_sum_all Cs (basedMap B.disksS φ) (contractionMap φ B.contrS) σs B.orientS).trans
      (congrArg (fun y => torsion Cs σs * y)
        (torsion_basedMap_of_contraction B.disksS φ B.contrS B.orientS))
  calc
    _ = torsion ((Cs.sum (basedMap B.disksS φ)).reindex B.eE B.eO)
        (B.eE.symm.trans ((σs.sumCongr B.orientS).trans B.eO)) :=
      congrArg (fun σ => torsion ((Cs.sum (basedMap B.disksS φ)).reindex B.eE B.eO) σ)
        B.horient.symm
    _ = torsion (Cs.sum (basedMap B.disksS φ)) (σs.sumCongr B.orientS) :=
      torsion_reindex' (Cs.sum (basedMap B.disksS φ)) (σs.sumCongr B.orientS) B.eE B.eO
    _ = _ := hsSum

omit [DecidableEq Es] [DecidableEq Os] in
theorem target_torsion (B : StableBasisComparisonA φ Cs Ct σs σt ε) :
    torsion (Ct.sum (basedMap B.disksT φ)) (σt.sumCongr B.orientT) =
      torsion Ct σt * φ (torsion B.disksT B.orientT) :=
  (torsion_sum_all Ct (basedMap B.disksT φ) (contractionMap φ B.contrT) σt B.orientT).trans
    (congrArg (fun y => torsion Ct σt * y)
      (torsion_basedMap_of_contraction B.disksT φ B.contrT B.orientT))

/-- **The comparison gives the exact determinant coordinate** (the tree's `torsion_eq`, over
`A`). PROVED. -/
theorem torsion_eq (B : StableBasisComparisonA φ Cs Ct σs σt ε) :
    torsion Cs σs = φ (ε : A) * torsion Ct σt := by
  have h := torsion_rebase_all ((Cs.sum (basedMap B.disksS φ)).reindex B.eE B.eO)
    B.bases.toField (σt.sumCongr B.orientT)
  have hbal : torsion Ct σt * φ (torsion B.disksT B.orientT) =
      φ B.bases.factor * (torsion Cs σs * φ (torsion B.disksS B.orientS)) := by
    calc
      _ = torsion (Ct.sum (basedMap B.disksT φ)) (σt.sumCongr B.orientT) := B.target_torsion.symm
      _ = torsion (((Cs.sum (basedMap B.disksS φ)).reindex B.eE B.eO).rebase B.bases.toField)
          (σt.sumCongr B.orientT) :=
        congrArg (fun X => torsion X (σt.sumCongr B.orientT)) B.hcomplex.symm
      _ = B.bases.toField.Po.det * (torsion Cs σs * φ (torsion B.disksS B.orientS)) *
          B.bases.toField.Qe.det := by rw [h, B.source_torsion]
      _ = (B.bases.toField.Po.det * B.bases.toField.Qe.det) *
          (torsion Cs σs * φ (torsion B.disksS B.orientS)) := by ring
      _ = _ := by rw [B.bases.factor_toField]
  have hf : φ (torsion B.disksT B.orientT) =
      φ B.bases.factor * φ (ε : A) * φ (torsion B.disksS B.orientS) := by
    rw [← map_mul, ← map_mul, B.hfactor]
  have hu : IsUnit (torsion B.disksS B.orientS) := by
    rw [← tau_eq_torsion B.disksS B.contrS]
    exact isUnit_tau B.disksS B.contrS B.orientS
  exact cancelDetFactorF (p := φ B.bases.factor) (e := φ (ε : A))
    (s := φ (torsion B.disksS B.orientS)) (t := φ (torsion B.disksT B.orientT))
    (v := torsion Cs σs) (w := torsion Ct σt)
    (B.bases.factor_isUnit.map φ).ne_zero (hu.map φ).ne_zero hbal hf

end StableBasisComparisonA

/-- The empty collection of disks over `A`. -/
def emptyDisksA : BasedCx A (Fin 0) (Fin 0) where
  degE := Fin.elim0
  degO := Fin.elim0
  even_degE := fun i => Fin.elim0 i
  odd_degO := fun i => Fin.elim0 i
  dOE := 0
  dEO := 0
  dd_E := by simp
  dd_O := by simp
  deg_dOE := fun i => Fin.elim0 i
  deg_dEO := fun i => Fin.elim0 i

/-- Its empty contraction. -/
def emptyDisksContractionA : Contraction (emptyDisksA (A := A)) where
  hOE := 0
  hEO := 0
  deg_hOE := fun i => Fin.elim0 i
  deg_hEO := fun i => Fin.elim0 i
  htpy_E := by ext i; exact Fin.elim0 i
  htpy_O := by ext i; exact Fin.elim0 i

theorem torsion_emptyDisksA : torsion (emptyDisksA (A := A)) (Equiv.refl _) = 1 := by
  rw [← tau_eq_torsion emptyDisksA emptyDisksContractionA]
  simp [tau]

/-- **The reflexive comparison over `A`** (non-vacuity of `StableBasisComparisonA`).
Definition. -/
def StableBasisComparisonA.refl (φ : A →+* K) (C : BasedCx K Es Os) (σ : Es ≃ Os) :
    StableBasisComparisonA φ C C σ σ 1 where
  ns := 0
  nt := 0
  disksS := emptyDisksA
  disksT := emptyDisksA
  contrS := emptyDisksContractionA
  contrT := emptyDisksContractionA
  orientS := Equiv.refl _
  orientT := Equiv.refl _
  eE := Equiv.refl _
  eO := Equiv.refl _
  bases := IntegralBasisChangeA.identity φ _
  hcomplex := by
    rw [IntegralBasisChangeA.rebase_identity]
    apply BasedCx.ext'
    · rfl
    · rfl
    · ext i j; rfl
    · ext i j; rfl
  horient := by ext i; rfl
  hfactor := by
    simp [IntegralBasisChangeA.factor, IntegralBasisChangeA.identity, torsion_emptyDisksA]

/-- **The augmented comparison over `A`**: the class row and the functional column are fixed.
Definition (data). -/
structure AugmentedBasisComparisonA (φ : A →+* K) (Cs : BasedCx K Es Os) (Ct : BasedCx K Et Ot)
    (σs : Es ≃ Os) (σt : Et ≃ Ot) (ε : Aˣ) (classS : Es) (classT : Et) (functionalS : Os)
    (functionalT : Ot)
    extends StableBasisComparisonA φ Cs Ct σs σt ε where
  hclassIndex : eE (Sum.inl classS) = Sum.inl classT
  hfunctionalIndex : eO (Sum.inl functionalS) = Sum.inl functionalT
  hclassPe : ∀ j, bases.Pe (Sum.inl classT) j = if j = Sum.inl classT then 1 else 0
  hclassQe : ∀ j, bases.Qe (Sum.inl classT) j = if j = Sum.inl classT then 1 else 0
  hfunctionalPo : ∀ i, bases.Po i (Sum.inl functionalT) = if i = Sum.inl functionalT then 1 else 0
  hfunctionalQo : ∀ i, bases.Qo i (Sum.inl functionalT) = if i = Sum.inl functionalT then 1 else 0

omit [IsDomain A] in
theorem oneRowA {I : Type*} [DecidableEq I] (i j : I) :
    (1 : Matrix I I A) i j = if j = i then 1 else 0 := by
  change (if i = j then 1 else 0) = if j = i then 1 else 0
  by_cases h : i = j
  · subst j
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- **The reflexive augmented comparison over `A`** (non-vacuity of
`AugmentedBasisComparisonA`). Definition. -/
def AugmentedBasisComparisonA.refl (φ : A →+* K) (C : BasedCx K Es Os) (σ : Es ≃ Os)
    (c : Es) (f : Os) : AugmentedBasisComparisonA φ C C σ σ 1 c c f f where
  toStableBasisComparisonA := StableBasisComparisonA.refl φ C σ
  hclassIndex := rfl
  hfunctionalIndex := rfl
  hclassPe := fun j => oneRowA (I := Es ⊕ Fin 0) (Sum.inl c) j
  hclassQe := fun j => oneRowA (I := Es ⊕ Fin 0) (Sum.inl c) j
  hfunctionalPo := fun i => Matrix.one_apply (n := Os ⊕ Fin 0) (α := A) (i := i) (j := Sum.inl f)
  hfunctionalQo := fun i => Matrix.one_apply (n := Os ⊕ Fin 0) (α := A) (i := i) (j := Sum.inl f)

end Generic

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport
