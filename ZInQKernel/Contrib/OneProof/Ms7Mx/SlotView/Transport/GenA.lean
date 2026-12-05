import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.CompareA
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.Gen

/-!
# Option A, A2: carrying an `A`-integral comparison along a re-basing; maps of coefficients

The `A`-forms of `Transport.Gen`: an `A`-integral comparison of `Cs` gives one of
`Cs.rebase P.toField` with the same unit and slots, for an `A`-integral basis change with
multiplier `1` that fixes the class row and the functional column. And a comparison over `A`
gives one over `B` along `ψ : A →+* B` compatible with the maps to `K`; in particular every
`Λ`-comparison of the tree gives an `𝒪`-comparison.

* `blkReA` and its lemmas, `inverseBlkA`, `inverseBlkA_rebase`, `inverseBlkA_factor`;
* **`AugmentedBasisComparisonA.ofRebase`** (definition);
* `IntegralBasisChangeA.mapRing` (definition), `mapRing_toField`, `mapRing_factor`,
  `basedMap_comp` (PROVED): the base-ring maps used to read a `Λ`-integral basis change
  `𝒪`-integrally. (The full comparison map `Λ → 𝒪` is in `Transport/BridgeA.lean`.)

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport

open Matrix
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.Ms7E3.Coordinate

variable {A K : Type*} [CommRing A] [Field K] {φ : A →+* K}

section Blocks

variable {ι κ τ : Type*}

/-- The block matrix `X ⊕ 1`, relabelled by `e` (over `A`). -/
abbrev blkReA [DecidableEq κ] (X : Matrix ι ι A) (e : ι ⊕ κ ≃ τ) : Matrix τ τ A :=
  (fromBlocks X 0 0 1).submatrix e.symm e.symm

theorem blkReA_mul [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq κ] (X Y : Matrix ι ι A)
    (e : ι ⊕ κ ≃ τ) : blkReA X e * blkReA Y e = blkReA (X * Y) e := by
  rw [blkReA, blkReA, submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem det_blkReA [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq ι] [DecidableEq κ]
    [DecidableEq τ] (X : Matrix ι ι A) (e : ι ⊕ κ ≃ τ) : (blkReA X e).det = X.det := by
  rw [blkReA, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem blkReA_row [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] (X : Matrix ι ι A)
    (e : ι ⊕ κ ≃ τ) {c : ι} {t : τ}
    (hX : ∀ j, X c j = if j = c then 1 else 0) (ht : e (Sum.inl c) = t) :
    ∀ j, blkReA X e t j = if j = t then 1 else 0 := by
  intro j
  have hs : e.symm t = Sum.inl c := by rw [← ht, Equiv.symm_apply_apply]
  simp only [blkReA, submatrix_apply, hs]
  rcases hj : e.symm j with a | a
  · rw [fromBlocks_apply₁₁, hX a]
    by_cases hac : a = c
    · subst hac
      have : j = t := by rw [← e.apply_symm_apply j, hj, ht]
      simp [this]
    · have : j ≠ t := fun h => hac (by rw [h, hs] at hj; exact (Sum.inl_injective hj).symm)
      simp [hac, this]
  · rw [fromBlocks_apply₁₂]
    have : j ≠ t := fun h => by rw [h, hs] at hj; exact Sum.inl_ne_inr hj
    simp [this]

theorem blkReA_col [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] (X : Matrix ι ι A)
    (e : ι ⊕ κ ≃ τ) {c : ι} {t : τ}
    (hX : ∀ i, X i c = if i = c then 1 else 0) (ht : e (Sum.inl c) = t) :
    ∀ i, blkReA X e i t = if i = t then 1 else 0 := by
  intro i
  have hs : e.symm t = Sum.inl c := by rw [← ht, Equiv.symm_apply_apply]
  simp only [blkReA, submatrix_apply, hs]
  rcases hi : e.symm i with a | a
  · rw [fromBlocks_apply₁₁, hX a]
    by_cases hac : a = c
    · subst hac
      have : i = t := by rw [← e.apply_symm_apply i, hi, ht]
      simp [this]
    · have : i ≠ t := fun h => hac (by rw [h, hs] at hi; exact (Sum.inl_injective hi).symm)
      simp [hac, this]
  · rw [fromBlocks_apply₂₁]
    have : i ≠ t := fun h => by rw [h, hs] at hi; exact Sum.inl_ne_inr hi
    simp [this]

theorem mul_row_of_unitA [Fintype τ] [DecidableEq τ] {X Y : Matrix τ τ A} {t : τ}
    (hX : ∀ j, X t j = if j = t then 1 else 0) : ∀ j, (X * Y) t j = Y t j := by
  intro j
  simp [mul_apply, hX]

theorem mul_col_of_unitA [Fintype τ] [DecidableEq τ] {X Y : Matrix τ τ A} {t : τ}
    (hY : ∀ i, Y i t = if i = t then 1 else 0) : ∀ i, (X * Y) i t = X i t := by
  intro i
  simp [mul_apply, hY]

theorem map_blkReA [DecidableEq κ] (X : Matrix ι ι A) (e : ι ⊕ κ ≃ τ) :
    (blkReA X e).map φ = (fromBlocks (X.map φ) 0 0 1).submatrix e.symm e.symm := by
  rw [blkReA, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _)]

end Blocks

section Rebase

variable [IsDomain A]

variable {Es Os Et Ot : Type*} [Fintype Es] [Fintype Os] [Fintype Et] [Fintype Ot]
  [DecidableEq Es] [DecidableEq Os] [DecidableEq Et] [DecidableEq Ot]
  {Cs : BasedCx K Es Os} {Ct : BasedCx K Et Ot} {σs : Es ≃ Os} {σt : Et ≃ Ot} {ε : Aˣ}

/-- The inverse of an `A`-integral basis change, block-extended and relabelled. Definition. -/
def inverseBlkA (P : IntegralBasisChangeA φ Cs) {ns nt : ℕ} (D : BasedCx K (Fin ns) (Fin ns))
    (eE : (Es ⊕ Fin ns) ≃ (Et ⊕ Fin nt)) (eO : (Os ⊕ Fin ns) ≃ (Ot ⊕ Fin nt)) :
    IntegralBasisChangeA φ (((Cs.rebase P.toField).sum D).reindex eE eO) where
  Pe := blkReA P.Qe eE
  Qe := blkReA P.Pe eE
  Po := blkReA P.Qo eO
  Qo := blkReA P.Po eO
  hPQe := by rw [blkReA_mul, mul_eq_one_comm.mp P.hPQe]; simp [blkReA]
  hPQo := by rw [blkReA_mul, mul_eq_one_comm.mp P.hPQo]; simp [blkReA]
  deg_Pe := HasDeg.submatrix_equiv (hasDeg_fromBlocks P.deg_Qe (hasDeg_one D.degE))
    eE.symm eE.symm
  deg_Qe := HasDeg.submatrix_equiv (hasDeg_fromBlocks P.deg_Pe (hasDeg_one D.degE))
    eE.symm eE.symm
  deg_Po := HasDeg.submatrix_equiv (hasDeg_fromBlocks P.deg_Qo (hasDeg_one D.degO))
    eO.symm eO.symm
  deg_Qo := HasDeg.submatrix_equiv (hasDeg_fromBlocks P.deg_Po (hasDeg_one D.degO))
    eO.symm eO.symm

omit [IsDomain A] in
theorem inverseBlkA_rebase (P : IntegralBasisChangeA φ Cs) {ns nt : ℕ}
    (D : BasedCx K (Fin ns) (Fin ns))
    (eE : (Es ⊕ Fin ns) ≃ (Et ⊕ Fin nt)) (eO : (Os ⊕ Fin ns) ≃ (Ot ⊕ Fin nt)) :
    (((Cs.rebase P.toField).sum D).reindex eE eO).rebase (inverseBlkA P D eE eO).toField =
      (Cs.sum D).reindex eE eO :=
  rebase_inverse_blk Cs P.toField D eE eO (inverseBlkA P D eE eO).toField
    (map_blkReA P.Qo eO) (map_blkReA P.Pe eE) (map_blkReA P.Qe eE) (map_blkReA P.Po eO)

omit [IsDomain A] in
theorem inverseBlkA_factor (P : IntegralBasisChangeA φ Cs) (hP : P.factor = 1) {ns nt : ℕ}
    (D : BasedCx K (Fin ns) (Fin ns))
    (eE : (Es ⊕ Fin ns) ≃ (Et ⊕ Fin nt)) (eO : (Os ⊕ Fin ns) ≃ (Ot ⊕ Fin nt)) :
    (inverseBlkA P D eE eO).factor = 1 := by
  change (blkReA P.Qo eO).det * (blkReA P.Pe eE).det = 1
  rw [det_blkReA, det_blkReA]
  have ho : P.Po.det * P.Qo.det = 1 := by rw [← det_mul, P.hPQo, det_one]
  have he : P.Pe.det * P.Qe.det = 1 := by rw [← det_mul, P.hPQe, det_one]
  have hf : P.Po.det * P.Qe.det = 1 := hP
  calc P.Qo.det * P.Pe.det = (P.Qo.det * P.Pe.det) * (P.Po.det * P.Qe.det) := by
        rw [hf, mul_one]
    _ = (P.Po.det * P.Qo.det) * (P.Pe.det * P.Qe.det) := by ring
    _ = 1 := by rw [ho, he, one_mul]

variable {cS : Es} {cT : Et} {fS : Os} {fT : Ot}

/-- The bases of the carried comparison over `A`. Definition. -/
def rebasedBasesA (B : AugmentedBasisComparisonA φ Cs Ct σs σt ε cS cT fS fT)
    (P : IntegralBasisChangeA φ Cs) :
    IntegralBasisChangeA φ (((Cs.rebase P.toField).sum (basedMap B.disksS φ)).reindex B.eE B.eO)
    where
  Pe := B.bases.Pe * (inverseBlkA P (basedMap B.disksS φ) B.eE B.eO).Pe
  Qe := (inverseBlkA P (basedMap B.disksS φ) B.eE B.eO).Qe * B.bases.Qe
  Po := B.bases.Po * (inverseBlkA P (basedMap B.disksS φ) B.eE B.eO).Po
  Qo := (inverseBlkA P (basedMap B.disksS φ) B.eE B.eO).Qo * B.bases.Qo
  hPQe := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (inverseBlkA P (basedMap B.disksS φ) B.eE B.eO).Pe,
      (inverseBlkA P (basedMap B.disksS φ) B.eE B.eO).hPQe, Matrix.one_mul, B.bases.hPQe]
  hPQo := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (inverseBlkA P (basedMap B.disksS φ) B.eE B.eO).Po,
      (inverseBlkA P (basedMap B.disksS φ) B.eE B.eO).hPQo, Matrix.one_mul, B.bases.hPQo]
  deg_Pe := (B.bases.deg_Pe.mul (inverseBlkA P (basedMap B.disksS φ) B.eE B.eO).deg_Pe).of_eq
    (by ring)
  deg_Qe := ((inverseBlkA P (basedMap B.disksS φ) B.eE B.eO).deg_Qe.mul B.bases.deg_Qe).of_eq
    (by ring)
  deg_Po := (B.bases.deg_Po.mul (inverseBlkA P (basedMap B.disksS φ) B.eE B.eO).deg_Po).of_eq
    (by ring)
  deg_Qo := ((inverseBlkA P (basedMap B.disksS φ) B.eE B.eO).deg_Qo.mul B.bases.deg_Qo).of_eq
    (by ring)

/-- **An `A`-integral comparison carried along an `A`-integral re-basing of the source** with
multiplier `1` fixing the class row and the functional column. Definition. -/
def AugmentedBasisComparisonA.ofRebase
    (B : AugmentedBasisComparisonA φ Cs Ct σs σt ε cS cT fS fT) (P : IntegralBasisChangeA φ Cs)
    (hP : P.factor = 1)
    (hPe : ∀ j, P.Pe cS j = if j = cS then 1 else 0)
    (hQe : ∀ j, P.Qe cS j = if j = cS then 1 else 0)
    (hPo : ∀ i, P.Po i fS = if i = fS then 1 else 0)
    (hQo : ∀ i, P.Qo i fS = if i = fS then 1 else 0) :
    AugmentedBasisComparisonA φ (Cs.rebase P.toField) Ct σs σt ε cS cT fS fT where
  ns := B.ns
  nt := B.nt
  disksS := B.disksS
  disksT := B.disksT
  contrS := B.contrS
  contrT := B.contrT
  orientS := B.orientS
  orientT := B.orientT
  eE := B.eE
  eO := B.eO
  bases := rebasedBasesA B P
  hcomplex :=
    rebase_rebase_of_eq _ _ _ (inverseBlkA P (basedMap B.disksS φ) B.eE B.eO).toField
      B.bases.toField (rebasedBasesA B P).toField
      (inverseBlkA_rebase P (basedMap B.disksS φ) B.eE B.eO) B.hcomplex
      Matrix.map_mul Matrix.map_mul Matrix.map_mul Matrix.map_mul
  horient := B.horient
  hfactor := by
    have h : (inverseBlkA P (basedMap B.disksS φ) B.eE B.eO).Po.det *
        (inverseBlkA P (basedMap B.disksS φ) B.eE B.eO).Qe.det = 1 :=
      inverseBlkA_factor P hP (basedMap B.disksS φ) B.eE B.eO
    have hB := B.hfactor
    change (rebasedBasesA B P).Po.det * (rebasedBasesA B P).Qe.det * (ε : A) *
        torsion B.disksS B.orientS = torsion B.disksT B.orientT
    change B.bases.Po.det * B.bases.Qe.det * (ε : A) * torsion B.disksS B.orientS =
      torsion B.disksT B.orientT at hB
    have e1 : (rebasedBasesA B P).Po.det = B.bases.Po.det *
        (inverseBlkA P (basedMap B.disksS φ) B.eE B.eO).Po.det := det_mul _ _
    have e2 : (rebasedBasesA B P).Qe.det =
        (inverseBlkA P (basedMap B.disksS φ) B.eE B.eO).Qe.det * B.bases.Qe.det := det_mul _ _
    rw [e1, e2, ← hB]
    linear_combination (B.bases.Po.det * B.bases.Qe.det * (ε : A) *
      torsion B.disksS B.orientS) * h
  hclassIndex := B.hclassIndex
  hfunctionalIndex := B.hfunctionalIndex
  hclassPe := by
    intro j
    change (B.bases.Pe * blkReA P.Qe B.eE) (Sum.inl cT) j = _
    rw [mul_row_of_unitA B.hclassPe]
    exact blkReA_row P.Qe B.eE hQe B.hclassIndex j
  hclassQe := by
    intro j
    change (blkReA P.Pe B.eE * B.bases.Qe) (Sum.inl cT) j = _
    rw [mul_row_of_unitA (blkReA_row P.Pe B.eE hPe B.hclassIndex)]
    exact B.hclassQe j
  hfunctionalPo := by
    intro i
    change (B.bases.Po * blkReA P.Qo B.eO) i (Sum.inl fT) = _
    rw [mul_col_of_unitA (blkReA_col P.Qo B.eO hQo B.hfunctionalIndex)]
    exact B.hfunctionalPo i
  hfunctionalQo := by
    intro i
    change (blkReA P.Po B.eO * B.bases.Qo) i (Sum.inl fT) = _
    rw [mul_col_of_unitA B.hfunctionalQo]
    exact blkReA_col P.Po B.eO hPo B.hfunctionalIndex i

end Rebase

section Maps

variable {E O : Type*} [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O]
  {B' : Type*} [CommRing B'] {φB : B' →+* K}

/-- An `A`-integral basis change read over `B'` along `ψ : A →+* B'` with `φB ∘ ψ = φ`.
Definition. -/
def IntegralBasisChangeA.mapRing {C : BasedCx K E O} (P : IntegralBasisChangeA φ C)
    (ψ : A →+* B') : IntegralBasisChangeA φB C where
  Pe := P.Pe.map ψ
  Qe := P.Qe.map ψ
  Po := P.Po.map ψ
  Qo := P.Qo.map ψ
  hPQe := by rw [← Matrix.map_mul, P.hPQe]; exact Matrix.map_one _ (map_zero _) (map_one _)
  hPQo := by rw [← Matrix.map_mul, P.hPQo]; exact Matrix.map_one _ (map_zero _) (map_one _)
  deg_Pe i j hij := P.deg_Pe i j (fun h0 => hij (by simp [h0]))
  deg_Qe i j hij := P.deg_Qe i j (fun h0 => hij (by simp [h0]))
  deg_Po i j hij := P.deg_Po i j (fun h0 => hij (by simp [h0]))
  deg_Qo i j hij := P.deg_Qo i j (fun h0 => hij (by simp [h0]))

theorem IntegralBasisChangeA.mapRing_toField {C : BasedCx K E O} (P : IntegralBasisChangeA φ C)
    (ψ : A →+* B') (hψ : φB.comp ψ = φ) : (P.mapRing (φB := φB) ψ).toField = P.toField := by
  cases P
  simp only [IntegralBasisChangeA.toField, IntegralBasisChangeA.mapRing]
  congr 1 <;> rw [Matrix.map_map, ← RingHom.coe_comp, hψ]

theorem IntegralBasisChangeA.mapRing_factor {C : BasedCx K E O} (P : IntegralBasisChangeA φ C)
    (ψ : A →+* B') : (P.mapRing (φB := φB) ψ).factor = ψ P.factor := by
  change (P.Po.map ψ).det * (P.Qe.map ψ).det = ψ (P.Po.det * P.Qe.det)
  rw [map_mul, RingHom.map_det, RingHom.map_det]
  rfl

/-- The map of coefficients of a based complex over `A`, then to `K`, is the based complex over
`A` taken to `K` directly. PROVED. -/
theorem basedMap_comp {m n : Type*} [Fintype m] [Fintype n] (D : BasedCx A m n) (ψ : A →+* B')
    (hψ : φB.comp ψ = φ) : basedMap (basedMap D ψ) φB = basedMap D φ := by
  refine BasedCx.ext' (C := basedMap (basedMap D ψ) φB) (C' := basedMap D φ) rfl rfl ?_ ?_
  · change (D.dOE.map ψ).map φB = D.dOE.map φ
    rw [Matrix.map_map, ← RingHom.coe_comp, hψ]
  · change (D.dEO.map ψ).map φB = D.dEO.map φ
    rw [Matrix.map_map, ← RingHom.coe_comp, hψ]

end Maps

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport
