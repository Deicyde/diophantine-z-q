import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Clr.StageHEGlue

/-!
# RelV-END (part B): an integral basis change gives a stable comparison up to a unit

* **`exists_stable_of_basisChange`** (PROVED): an integral basis change carrying one based
  complex onto another (no disks), with matching orientations, gives a
  `StableBasisComparison` at SOME unit `ε : Λˣ` (namely the inverse of the basis-change factor).
* **`exists_augmented_of_basisChange`** (PROVED): the augmented version, given that the index
  maps send the class / functional slots to the class / functional slots and the basis change
  fixes their rows / columns.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelEnd

open ZInQ.Contrib.CloudB3RC53.Torsion (BasedCx torsion)
open ZInQ.Contrib.OneProof.Ms7E3.Coordinate (IntegralBasisChange StableBasisComparison
  AugmentedBasisComparison basedMap emptyDisks emptyDisksContraction)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Determinant (OO)

variable {Es Os Et Ot : Type} [Fintype Es] [Fintype Os] [Fintype Et] [Fintype Ot]
  [DecidableEq Es] [DecidableEq Os] [DecidableEq Et] [DecidableEq Ot]

/-- The padded source complex with no disks. Definition. -/
abbrev padS (Cs : BasedCx (FractionRing OO) Es Os) (eE : Es ⊕ Fin 0 ≃ Et ⊕ Fin 0)
    (eO : Os ⊕ Fin 0 ≃ Ot ⊕ Fin 0) : BasedCx (FractionRing OO) (Et ⊕ Fin 0) (Ot ⊕ Fin 0) :=
  (Cs.sum (basedMap emptyDisks (algebraMap Lambda (FractionRing OO)))).reindex eE eO

/-- The factor of an integral basis change is a unit. PROVED. -/
theorem isUnit_factor {E O : Type} [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O]
    {C : BasedCx (FractionRing OO) E O} (P : IntegralBasisChange C) : IsUnit P.factor := by
  unfold IntegralBasisChange.factor
  refine IsUnit.mul ?_ ?_
  · exact ⟨Units.mkOfMulEqOne P.Po.det P.Qo.det
      (by rw [← Matrix.det_mul, P.hPQo, Matrix.det_one]), rfl⟩
  · exact ⟨Units.mkOfMulEqOne P.Qe.det P.Pe.det
      (by rw [mul_comm, ← Matrix.det_mul, P.hPQe, Matrix.det_one]), rfl⟩

omit [DecidableEq Es] [DecidableEq Os] in
/-- **A stable comparison at some unit** from an integral basis change with no disks. PROVED. -/
theorem exists_stable_of_basisChange (Cs : BasedCx (FractionRing OO) Es Os)
    (Ct : BasedCx (FractionRing OO) Et Ot) (σs : Es ≃ Os) (σt : Et ≃ Ot)
    (eE : Es ⊕ Fin 0 ≃ Et ⊕ Fin 0) (eO : Os ⊕ Fin 0 ≃ Ot ⊕ Fin 0)
    (P : IntegralBasisChange (padS Cs eE eO))
    (hc : (padS Cs eE eO).rebase P.toField =
      Ct.sum (basedMap emptyDisks (algebraMap Lambda (FractionRing OO))))
    (ho : eE.symm.trans ((σs.sumCongr (Equiv.refl (Fin 0))).trans eO) =
      σt.sumCongr (Equiv.refl (Fin 0))) :
    ∃ ε : Lambdaˣ, Nonempty (StableBasisComparison Cs Ct σs σt ε) := by
  obtain ⟨u, hu⟩ := isUnit_factor P
  refine ⟨u⁻¹, ⟨{
    ns := 0
    nt := 0
    disksS := emptyDisks
    disksT := emptyDisks
    contrS := emptyDisksContraction
    contrT := emptyDisksContraction
    orientS := Equiv.refl (Fin 0)
    orientT := Equiv.refl (Fin 0)
    eE := eE
    eO := eO
    bases := P
    hcomplex := hc
    horient := ho
    hfactor := ?_ }⟩⟩
  rw [← hu, Units.mul_inv, one_mul]

omit [DecidableEq Es] [DecidableEq Os] in
/-- **An augmented comparison at some unit** from an integral basis change with no disks, fixing
the class row and functional column. PROVED. -/
theorem exists_augmented_of_basisChange (Cs : BasedCx (FractionRing OO) Es Os)
    (Ct : BasedCx (FractionRing OO) Et Ot) (σs : Es ≃ Os) (σt : Et ≃ Ot)
    (cS : Es) (cT : Et) (fS : Os) (fT : Ot)
    (eE : Es ⊕ Fin 0 ≃ Et ⊕ Fin 0) (eO : Os ⊕ Fin 0 ≃ Ot ⊕ Fin 0)
    (P : IntegralBasisChange (padS Cs eE eO))
    (hc : (padS Cs eE eO).rebase P.toField =
      Ct.sum (basedMap emptyDisks (algebraMap Lambda (FractionRing OO))))
    (ho : eE.symm.trans ((σs.sumCongr (Equiv.refl (Fin 0))).trans eO) =
      σt.sumCongr (Equiv.refl (Fin 0)))
    (hcI : eE (Sum.inl cS) = Sum.inl cT) (hfI : eO (Sum.inl fS) = Sum.inl fT)
    (hPe : ∀ j, P.Pe (Sum.inl cT) j = if j = Sum.inl cT then 1 else 0)
    (hQe : ∀ j, P.Qe (Sum.inl cT) j = if j = Sum.inl cT then 1 else 0)
    (hPo : ∀ i, P.Po i (Sum.inl fT) = if i = Sum.inl fT then 1 else 0)
    (hQo : ∀ i, P.Qo i (Sum.inl fT) = if i = Sum.inl fT then 1 else 0) :
    ∃ ε : Lambdaˣ, Nonempty (AugmentedBasisComparison Cs Ct σs σt ε cS cT fS fT) := by
  obtain ⟨u, hu⟩ := isUnit_factor P
  refine ⟨u⁻¹, ⟨{
    ns := 0
    nt := 0
    disksS := emptyDisks
    disksT := emptyDisks
    contrS := emptyDisksContraction
    contrT := emptyDisksContraction
    orientS := Equiv.refl (Fin 0)
    orientT := Equiv.refl (Fin 0)
    eE := eE
    eO := eO
    bases := P
    hcomplex := hc
    horient := ho
    hfactor := ?_
    hclassIndex := hcI
    hfunctionalIndex := hfI
    hclassPe := hPe
    hclassQe := hQe
    hfunctionalPo := hPo
    hfunctionalQo := hQo }⟩⟩
  rw [← hu, Units.mul_inv, one_mul]
