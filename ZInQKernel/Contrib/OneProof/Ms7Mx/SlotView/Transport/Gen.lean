import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClrInputsV

/-!
# The transport (T), generic part: carrying a source-basis comparison along a re-basing

Manuscript `diophantine_zq.tex`, Lemma 9.7 and Proposition 9.8 (tex 5394–5425, 5509–5530,
5605–5617; the comparison tex 4183–4194).

The clearing source `Z.src'` of `ClrInputsV` is the genuine source re-based twice: by the group-ring
bases of (S1′) and by the constant Smith bases. A source-basis comparison of the un-rebased source
is carried to the re-based one exactly when the specialized basis multiplier is `1`:
`StableBasisComparison.torsion_eq` gives `torsion Cs = ε · torsion Ct` for every comparison, and a
re-basing multiplies the source torsion by its multiplier (`torsion_rebase_all`). Unit disks do not
help, since a disk's basis change enters the multiplier and the disk torsion alike. The multiplier
is therefore a hypothesis (`P.factor = 1`), to be met by normalizing the bases.

* `HasDeg.submatrix_equiv`, `rebase_rebase_of_eq`, `rebase_inverse_blk` (PROVED, over any
  commutative ring);
* `blkRe` (definition) and its row, column, product and determinant lemmas (PROVED);
* `inverseBlk` (definition): the inverse integral basis change, extended by the identity on the
  disks and relabelled; `inverseBlk_rebase`, `inverseBlk_factor` (PROVED);
* `rebasedBases` (definition): the inverse re-basing followed by the bases of a comparison;
* **`AugmentedBasisComparison.ofRebase`** (definition): a comparison of `Cs` gives one of
  `Cs.rebase P.toField` with the same unit and the same class and functional slots, for an integral
  basis change `P` with multiplier `1` that fixes the class row and the functional column.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport

open Matrix
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.Ms7E3.Coordinate

/-- The algebra map `Λ → Frac 𝒪`. -/
local notation "φΛ" => algebraMap Lambda (FractionRing OO)

section Generic

variable {R : Type*} [CommRing R]

/-- Relabelling both index types keeps the degree. PROVED. -/
theorem HasDeg.submatrix_equiv {m n m' n' : Type*} {X : Matrix m n R} {bm : m → ℤ}
    {bn : n → ℤ} {a : ℤ} (h : HasDeg X bm bn a) (em : m' ≃ m) (en : n' ≃ n) :
    HasDeg (X.submatrix em en) (bm ∘ em) (bn ∘ en) a := fun i j hij => h (em i) (en j) hij

variable {κe κo : Type*} [Fintype κe] [Fintype κo] [DecidableEq κe] [DecidableEq κo]

/-- **Two successive re-basings are one**, for a basis change whose matrices are the products.
PROVED. -/
theorem rebase_rebase_of_eq (C C0 Ct : BasedCx R κe κo) (P : GradedBasisChange C)
    (Q : GradedBasisChange C0) (S : GradedBasisChange C) (hinv : C.rebase P = C0)
    (hB : C0.rebase Q = Ct) (hPo : S.Po = Q.Po * P.Po) (hQe : S.Qe = P.Qe * Q.Qe)
    (hPe : S.Pe = Q.Pe * P.Pe) (hQo : S.Qo = P.Qo * Q.Qo) : C.rebase S = Ct := by
  subst hB
  subst hinv
  refine BasedCx.ext' (C := _) (C' := _) rfl rfl ?_ ?_
  · change S.Po * C.dOE * S.Qe = Q.Po * (P.Po * C.dOE * P.Qe) * Q.Qe
    rw [hPo, hQe]
    simp only [Matrix.mul_assoc]
  · change S.Pe * C.dEO * S.Qo = Q.Pe * (P.Pe * C.dEO * P.Qo) * Q.Qo
    rw [hPe, hQo]
    simp only [Matrix.mul_assoc]

variable {κe' κo' τe τo : Type*} [Fintype κe'] [Fintype κo'] [DecidableEq κe'] [DecidableEq κo']
  [Fintype τe] [Fintype τo] [DecidableEq τe] [DecidableEq τo]

/-- **The inverse basis change, extended by the identity on a summand and relabelled, undoes a
re-basing.** PROVED. -/
theorem rebase_inverse_blk (C : BasedCx R κe κo) (P : GradedBasisChange C)
    (D : BasedCx R κe' κo') (eE : κe ⊕ κe' ≃ τe) (eO : κo ⊕ κo' ≃ τo)
    (X : GradedBasisChange (((C.rebase P).sum D).reindex eE eO))
    (hPo : X.Po = (fromBlocks P.Qo 0 0 1).submatrix eO.symm eO.symm)
    (hQe : X.Qe = (fromBlocks P.Pe 0 0 1).submatrix eE.symm eE.symm)
    (hPe : X.Pe = (fromBlocks P.Qe 0 0 1).submatrix eE.symm eE.symm)
    (hQo : X.Qo = (fromBlocks P.Po 0 0 1).submatrix eO.symm eO.symm) :
    (((C.rebase P).sum D).reindex eE eO).rebase X = (C.sum D).reindex eE eO := by
  have hQPo : P.Qo * P.Po = 1 := mul_eq_one_comm.mp P.hPQo
  have hQPe : P.Qe * P.Pe = 1 := mul_eq_one_comm.mp P.hPQe
  refine BasedCx.ext' (C := _) (C' := _) rfl rfl ?_ ?_
  · change X.Po * (fromBlocks (P.Po * C.dOE * P.Qe) 0 0 D.dOE).submatrix eO.symm eE.symm * X.Qe =
      (fromBlocks C.dOE 0 0 D.dOE).submatrix eO.symm eE.symm
    rw [hPo, hQe, submatrix_mul_equiv, submatrix_mul_equiv, fromBlocks_multiply,
      fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one]
    have hX : P.Qo * (P.Po * C.dOE * P.Qe) * P.Pe = C.dOE := by
      calc P.Qo * (P.Po * C.dOE * P.Qe) * P.Pe = (P.Qo * P.Po) * C.dOE * (P.Qe * P.Pe) := by
            simp only [Matrix.mul_assoc]
        _ = C.dOE := by rw [hQPo, hQPe, Matrix.one_mul, Matrix.mul_one]
    rw [hX]
  · change X.Pe * (fromBlocks (P.Pe * C.dEO * P.Qo) 0 0 D.dEO).submatrix eE.symm eO.symm * X.Qo =
      (fromBlocks C.dEO 0 0 D.dEO).submatrix eE.symm eO.symm
    rw [hPe, hQo, submatrix_mul_equiv, submatrix_mul_equiv, fromBlocks_multiply,
      fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one]
    have hX : P.Qe * (P.Pe * C.dEO * P.Qo) * P.Po = C.dEO := by
      calc P.Qe * (P.Pe * C.dEO * P.Qo) * P.Po = (P.Qe * P.Pe) * C.dEO * (P.Qo * P.Po) := by
            simp only [Matrix.mul_assoc]
        _ = C.dEO := by rw [hQPo, hQPe, Matrix.one_mul, Matrix.mul_one]
    rw [hX]

end Generic

section Blocks

variable {ι κ τ : Type*}

/-- The block matrix `A ⊕ 1`, relabelled by `e`. -/
abbrev blkRe [DecidableEq κ] (A : Matrix ι ι Lambda) (e : ι ⊕ κ ≃ τ) : Matrix τ τ Lambda :=
  (fromBlocks A 0 0 1).submatrix e.symm e.symm

theorem blkRe_mul [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq κ] (A B : Matrix ι ι Lambda)
    (e : ι ⊕ κ ≃ τ) : blkRe A e * blkRe B e = blkRe (A * B) e := by
  rw [blkRe, blkRe, submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem det_blkRe [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq ι] [DecidableEq κ]
    [DecidableEq τ] (A : Matrix ι ι Lambda) (e : ι ⊕ κ ≃ τ) : (blkRe A e).det = A.det := by
  rw [blkRe, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one]

/-- A unit row of `A` at `c` gives a unit row of the relabelled block matrix. PROVED. -/
theorem blkRe_row [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] (A : Matrix ι ι Lambda)
    (e : ι ⊕ κ ≃ τ) {c : ι} {t : τ}
    (hA : ∀ j, A c j = if j = c then 1 else 0) (ht : e (Sum.inl c) = t) :
    ∀ j, blkRe A e t j = if j = t then 1 else 0 := by
  intro j
  have hs : e.symm t = Sum.inl c := by rw [← ht, Equiv.symm_apply_apply]
  simp only [blkRe, submatrix_apply, hs]
  rcases hj : e.symm j with a | a
  · rw [fromBlocks_apply₁₁, hA a]
    by_cases hac : a = c
    · subst hac
      have : j = t := by rw [← e.apply_symm_apply j, hj, ht]
      simp [this]
    · have : j ≠ t := fun h => hac (by rw [h, hs] at hj; exact (Sum.inl_injective hj).symm)
      simp [hac, this]
  · rw [fromBlocks_apply₁₂]
    have : j ≠ t := fun h => by rw [h, hs] at hj; exact Sum.inl_ne_inr hj
    simp [this]

/-- A unit column of `A` at `c` gives a unit column of the relabelled block matrix. PROVED. -/
theorem blkRe_col [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] (A : Matrix ι ι Lambda)
    (e : ι ⊕ κ ≃ τ) {c : ι} {t : τ}
    (hA : ∀ i, A i c = if i = c then 1 else 0) (ht : e (Sum.inl c) = t) :
    ∀ i, blkRe A e i t = if i = t then 1 else 0 := by
  intro i
  have hs : e.symm t = Sum.inl c := by rw [← ht, Equiv.symm_apply_apply]
  simp only [blkRe, submatrix_apply, hs]
  rcases hi : e.symm i with a | a
  · rw [fromBlocks_apply₁₁, hA a]
    by_cases hac : a = c
    · subst hac
      have : i = t := by rw [← e.apply_symm_apply i, hi, ht]
      simp [this]
    · have : i ≠ t := fun h => hac (by rw [h, hs] at hi; exact (Sum.inl_injective hi).symm)
      simp [hac, this]
  · rw [fromBlocks_apply₂₁]
    have : i ≠ t := fun h => by rw [h, hs] at hi; exact Sum.inl_ne_inr hi
    simp [this]

/-- A unit row of a left factor selects the row of the right factor. PROVED. -/
theorem mul_row_of_unit [Fintype τ] [DecidableEq τ] {X Y : Matrix τ τ Lambda} {t : τ}
    (hX : ∀ j, X t j = if j = t then 1 else 0) : ∀ j, (X * Y) t j = Y t j := by
  intro j
  simp [mul_apply, hX]

/-- A unit column of a right factor selects the column of the left factor. PROVED. -/
theorem mul_col_of_unit [Fintype τ] [DecidableEq τ] {X Y : Matrix τ τ Lambda} {t : τ}
    (hY : ∀ i, Y i t = if i = t then 1 else 0) : ∀ i, (X * Y) i t = X i t := by
  intro i
  simp [mul_apply, hY]

theorem map_blkRe [DecidableEq κ] (A : Matrix ι ι Lambda) (e : ι ⊕ κ ≃ τ) :
    (blkRe A e).map φΛ = (fromBlocks (A.map φΛ) 0 0 1).submatrix e.symm e.symm := by
  rw [blkRe, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _)]

end Blocks

section Rebase

variable {Es Os Et Ot : Type*} [Fintype Es] [Fintype Os] [Fintype Et] [Fintype Ot]
  [DecidableEq Es] [DecidableEq Os] [DecidableEq Et] [DecidableEq Ot]
  {Cs : BasedCx (FractionRing OO) Es Os} {Ct : BasedCx (FractionRing OO) Et Ot}
  {σs : Es ≃ Os} {σt : Et ≃ Ot} {ε : Lambdaˣ}

/-- **The inverse of an integral basis change of `Cs`**, extended by the identity on the source
disks and relabelled as in a comparison: an integral basis change of the relabelled sum for the
re-based source. Definition. -/
def inverseBlk (P : IntegralBasisChange Cs) {ns nt : ℕ}
    (D : BasedCx (FractionRing OO) (Fin ns) (Fin ns))
    (eE : (Es ⊕ Fin ns) ≃ (Et ⊕ Fin nt)) (eO : (Os ⊕ Fin ns) ≃ (Ot ⊕ Fin nt)) :
    IntegralBasisChange (((Cs.rebase P.toField).sum D).reindex eE eO) where
  Pe := blkRe P.Qe eE
  Qe := blkRe P.Pe eE
  Po := blkRe P.Qo eO
  Qo := blkRe P.Po eO
  hPQe := by rw [blkRe_mul, mul_eq_one_comm.mp P.hPQe]; simp [blkRe]
  hPQo := by rw [blkRe_mul, mul_eq_one_comm.mp P.hPQo]; simp [blkRe]
  deg_Pe := HasDeg.submatrix_equiv (hasDeg_fromBlocks P.deg_Qe (hasDeg_one D.degE))
    eE.symm eE.symm
  deg_Qe := HasDeg.submatrix_equiv (hasDeg_fromBlocks P.deg_Pe (hasDeg_one D.degE))
    eE.symm eE.symm
  deg_Po := HasDeg.submatrix_equiv (hasDeg_fromBlocks P.deg_Qo (hasDeg_one D.degO))
    eO.symm eO.symm
  deg_Qo := HasDeg.submatrix_equiv (hasDeg_fromBlocks P.deg_Po (hasDeg_one D.degO))
    eO.symm eO.symm

/-- **The inverse basis change undoes the re-basing** on the relabelled sum. PROVED. -/
theorem inverseBlk_rebase (P : IntegralBasisChange Cs) {ns nt : ℕ}
    (D : BasedCx (FractionRing OO) (Fin ns) (Fin ns))
    (eE : (Es ⊕ Fin ns) ≃ (Et ⊕ Fin nt)) (eO : (Os ⊕ Fin ns) ≃ (Ot ⊕ Fin nt)) :
    (((Cs.rebase P.toField).sum D).reindex eE eO).rebase (inverseBlk P D eE eO).toField =
      (Cs.sum D).reindex eE eO :=
  rebase_inverse_blk Cs P.toField D eE eO (inverseBlk P D eE eO).toField
    (map_blkRe P.Qo eO) (map_blkRe P.Pe eE) (map_blkRe P.Qe eE) (map_blkRe P.Po eO)

/-- The multiplier of the inverse basis change is `1` when that of `P` is. PROVED. -/
theorem inverseBlk_factor (P : IntegralBasisChange Cs) (hP : P.factor = 1) {ns nt : ℕ}
    (D : BasedCx (FractionRing OO) (Fin ns) (Fin ns))
    (eE : (Es ⊕ Fin ns) ≃ (Et ⊕ Fin nt)) (eO : (Os ⊕ Fin ns) ≃ (Ot ⊕ Fin nt)) :
    (inverseBlk P D eE eO).factor = 1 := by
  change (blkRe P.Qo eO).det * (blkRe P.Pe eE).det = 1
  rw [det_blkRe, det_blkRe]
  have ho : P.Po.det * P.Qo.det = 1 := by rw [← det_mul, P.hPQo, det_one]
  have he : P.Pe.det * P.Qe.det = 1 := by rw [← det_mul, P.hPQe, det_one]
  have hf : P.Po.det * P.Qe.det = 1 := hP
  calc P.Qo.det * P.Pe.det = (P.Qo.det * P.Pe.det) * (P.Po.det * P.Qe.det) := by
        rw [hf, mul_one]
    _ = (P.Po.det * P.Qo.det) * (P.Pe.det * P.Qe.det) := by ring
    _ = 1 := by rw [ho, he, one_mul]

variable {cS : Es} {cT : Et} {fS : Os} {fT : Ot}

/-- **The bases of the carried comparison**: the inverse re-basing, then the given bases.
Definition. -/
def rebasedBases (B : AugmentedBasisComparison Cs Ct σs σt ε cS cT fS fT)
    (P : IntegralBasisChange Cs) :
    IntegralBasisChange (((Cs.rebase P.toField).sum (basedMap B.disksS φΛ)).reindex B.eE B.eO)
    where
  Pe := B.bases.Pe * (inverseBlk P (basedMap B.disksS φΛ) B.eE B.eO).Pe
  Qe := (inverseBlk P (basedMap B.disksS φΛ) B.eE B.eO).Qe * B.bases.Qe
  Po := B.bases.Po * (inverseBlk P (basedMap B.disksS φΛ) B.eE B.eO).Po
  Qo := (inverseBlk P (basedMap B.disksS φΛ) B.eE B.eO).Qo * B.bases.Qo
  hPQe := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (inverseBlk P (basedMap B.disksS φΛ) B.eE B.eO).Pe,
      (inverseBlk P (basedMap B.disksS φΛ) B.eE B.eO).hPQe, Matrix.one_mul, B.bases.hPQe]
  hPQo := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (inverseBlk P (basedMap B.disksS φΛ) B.eE B.eO).Po,
      (inverseBlk P (basedMap B.disksS φΛ) B.eE B.eO).hPQo, Matrix.one_mul, B.bases.hPQo]
  deg_Pe := (B.bases.deg_Pe.mul (inverseBlk P (basedMap B.disksS φΛ) B.eE B.eO).deg_Pe).of_eq
    (by ring)
  deg_Qe := ((inverseBlk P (basedMap B.disksS φΛ) B.eE B.eO).deg_Qe.mul B.bases.deg_Qe).of_eq
    (by ring)
  deg_Po := (B.bases.deg_Po.mul (inverseBlk P (basedMap B.disksS φΛ) B.eE B.eO).deg_Po).of_eq
    (by ring)
  deg_Qo := ((inverseBlk P (basedMap B.disksS φΛ) B.eE B.eO).deg_Qo.mul B.bases.deg_Qo).of_eq
    (by ring)

/-- **A comparison carried along an integral re-basing of the source** with multiplier `1` that
fixes the class row and the functional column: the same unit, disks, relabellings and slots.
Definition. -/
def AugmentedBasisComparison.ofRebase
    (B : AugmentedBasisComparison Cs Ct σs σt ε cS cT fS fT) (P : IntegralBasisChange Cs)
    (hP : P.factor = 1)
    (hPe : ∀ j, P.Pe cS j = if j = cS then 1 else 0)
    (hQe : ∀ j, P.Qe cS j = if j = cS then 1 else 0)
    (hPo : ∀ i, P.Po i fS = if i = fS then 1 else 0)
    (hQo : ∀ i, P.Qo i fS = if i = fS then 1 else 0) :
    AugmentedBasisComparison (Cs.rebase P.toField) Ct σs σt ε cS cT fS fT where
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
  bases := rebasedBases B P
  hcomplex :=
    rebase_rebase_of_eq _ _ _ (inverseBlk P (basedMap B.disksS φΛ) B.eE B.eO).toField
      B.bases.toField (rebasedBases B P).toField
      (inverseBlk_rebase P (basedMap B.disksS φΛ) B.eE B.eO) B.hcomplex
      Matrix.map_mul Matrix.map_mul Matrix.map_mul Matrix.map_mul
  horient := B.horient
  hfactor := by
    have h : (inverseBlk P (basedMap B.disksS φΛ) B.eE B.eO).Po.det *
        (inverseBlk P (basedMap B.disksS φΛ) B.eE B.eO).Qe.det = 1 :=
      inverseBlk_factor P hP (basedMap B.disksS φΛ) B.eE B.eO
    have hB := B.hfactor
    change (rebasedBases B P).Po.det * (rebasedBases B P).Qe.det * (ε : Lambda) *
        torsion B.disksS B.orientS = torsion B.disksT B.orientT
    change B.bases.Po.det * B.bases.Qe.det * (ε : Lambda) * torsion B.disksS B.orientS =
      torsion B.disksT B.orientT at hB
    have e1 : (rebasedBases B P).Po.det = B.bases.Po.det *
        (inverseBlk P (basedMap B.disksS φΛ) B.eE B.eO).Po.det := det_mul _ _
    have e2 : (rebasedBases B P).Qe.det =
        (inverseBlk P (basedMap B.disksS φΛ) B.eE B.eO).Qe.det * B.bases.Qe.det := det_mul _ _
    rw [e1, e2, ← hB]
    linear_combination (B.bases.Po.det * B.bases.Qe.det * (ε : Lambda) *
      torsion B.disksS B.orientS) * h
  hclassIndex := B.hclassIndex
  hfunctionalIndex := B.hfunctionalIndex
  hclassPe := by
    intro j
    change (B.bases.Pe * blkRe P.Qe B.eE) (Sum.inl cT) j = _
    rw [mul_row_of_unit B.hclassPe]
    exact blkRe_row P.Qe B.eE hQe B.hclassIndex j
  hclassQe := by
    intro j
    change (blkRe P.Pe B.eE * B.bases.Qe) (Sum.inl cT) j = _
    rw [mul_row_of_unit (blkRe_row P.Pe B.eE hPe B.hclassIndex)]
    exact B.hclassQe j
  hfunctionalPo := by
    intro i
    change (B.bases.Po * blkRe P.Qo B.eO) i (Sum.inl fT) = _
    rw [mul_col_of_unit (blkRe_col P.Qo B.eO hQo B.hfunctionalIndex)]
    exact B.hfunctionalPo i
  hfunctionalQo := by
    intro i
    change (blkRe P.Po B.eO * B.bases.Qo) i (Sum.inl fT) = _
    rw [mul_col_of_unit B.hfunctionalQo]
    exact blkRe_col P.Po B.eO hPo B.hfunctionalIndex i

end Rebase

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport
