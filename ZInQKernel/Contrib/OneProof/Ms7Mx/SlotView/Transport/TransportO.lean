import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.GenA
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.ChainV2

/-!
# Option A, A3: the transport (T) for `𝒪`-integral comparisons

Manuscript `diophantine_zq.tex`, Lemma 9.7 and Proposition 9.8 (tex 5394–5425, 5509–5530,
5605–5617).

The `𝒪`-form of `transportAt`: an `𝒪`-integral comparison of the specialized model of the genuine
source carries to the doubly re-based source, with the same target, unit and slots. The basis
change is the tree's `Λ`-integral `carryBasis`, read `𝒪`-integrally along `Λ → 𝒪`.

* `ibcToO` (definition), `ibcToO_toField`, `ibcToO_factor`, `map_unitRow`,
  `map_unitCol` (PROVED);
* `augCongrSrcO` (definition); **`transportAtO`** (definition).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport

open Matrix Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup signEval sgnChar)
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (σFull)
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7E3.Coordinate
open ZInQ.Contrib.OneProof.Ms7Mx.E3

section Read

variable {E O : Type*} [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O]

theorem algebraMap_comp_lamOO :
    (algebraMap OO (FractionRing OO)).comp (algebraMap Lambda OO) =
      algebraMap Lambda (FractionRing OO) :=
  (IsScalarTower.algebraMap_eq Lambda OO (FractionRing OO)).symm

/-- **A tree (`Λ`-integral) basis change read `𝒪`-integrally.** Definition. -/
def ibcToO {C : BasedCx (FractionRing OO) E O} (P : IntegralBasisChange C) :
    IntegralBasisChangeA (algebraMap OO (FractionRing OO)) C where
  Pe := P.Pe.map (algebraMap Lambda OO)
  Qe := P.Qe.map (algebraMap Lambda OO)
  Po := P.Po.map (algebraMap Lambda OO)
  Qo := P.Qo.map (algebraMap Lambda OO)
  hPQe := by rw [← Matrix.map_mul, P.hPQe]; exact Matrix.map_one _ (map_zero _) (map_one _)
  hPQo := by rw [← Matrix.map_mul, P.hPQo]; exact Matrix.map_one _ (map_zero _) (map_one _)
  deg_Pe i j hij := P.deg_Pe i j (fun h0 => hij (by simp [h0]))
  deg_Qe i j hij := P.deg_Qe i j (fun h0 => hij (by simp [h0]))
  deg_Po i j hij := P.deg_Po i j (fun h0 => hij (by simp [h0]))
  deg_Qo i j hij := P.deg_Qo i j (fun h0 => hij (by simp [h0]))

theorem ibcToO_toField {C : BasedCx (FractionRing OO) E O}
    (P : IntegralBasisChange C) : (ibcToO P).toField = P.toField := by
  cases P
  simp only [IntegralBasisChangeA.toField, IntegralBasisChange.toField]
  congr 1

theorem ibcToO_factor {C : BasedCx (FractionRing OO) E O}
    (P : IntegralBasisChange C) : (ibcToO P).factor = algebraMap Lambda OO P.factor := by
  change (P.Po.map (algebraMap Lambda OO)).det * (P.Qe.map (algebraMap Lambda OO)).det =
    algebraMap Lambda OO (P.Po.det * P.Qe.det)
  rw [map_mul, RingHom.map_det, RingHom.map_det]
  rfl

theorem map_unitRow {ι : Type*} [DecidableEq ι] {M : Matrix ι ι Lambda} {c : ι}
    (h : ∀ j, M c j = if j = c then 1 else 0) :
    ∀ j, (M.map (algebraMap Lambda OO)) c j = if j = c then 1 else 0 := fun j => by
  rw [Matrix.map_apply, h j]
  split_ifs <;> simp

theorem map_unitCol {ι : Type*} [DecidableEq ι] {M : Matrix ι ι Lambda} {c : ι}
    (h : ∀ i, M i c = if i = c then 1 else 0) :
    ∀ i, (M.map (algebraMap Lambda OO)) i c = if i = c then 1 else 0 := fun i => by
  rw [Matrix.map_apply, h i]
  split_ifs <;> simp

end Read

section Carry

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N] (src : HomotopyFamilySource b N)
  (W : FullBases (MonoidAlgebra Lam (SignGroup b)) src.m0 src.m1 src.m2 N)
  (P : ConstBases (rebaseSourceR src W).m0 (rebaseSourceR src W).m1 (rebaseSourceR src W).m2)
  (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (x : Addr b)

/-- Equal sources carry `𝒪`-comparisons of their specialized models. Definition. -/
def augCongrSrcO {T1 T2 : HomotopyFamilySource b N} (h : T1 = T2)
    {Et Ot : Type} [Fintype Et] [Fintype Ot] [DecidableEq Et] [DecidableEq Ot]
    {Ct : BasedCx (FractionRing OO) Et Ot} {σt : Et ≃ Ot} {ε : OOˣ} {cT : Et} {fT : Ot}
    (B : AugmentedBasisComparisonA (algebraMap OO (FractionRing OO)) (augS U hU x T1) Ct
      (σFull T1.m0 T1.m1 T1.m2 N) σt ε (Sum.inl (Sum.inr ())) cT (Sum.inr (Sum.inr ())) fT) :
    AugmentedBasisComparisonA (algebraMap OO (FractionRing OO)) (augS U hU x T2) Ct
      (σFull T2.m0 T2.m1 T2.m2 N) σt ε (Sum.inl (Sum.inr ())) cT (Sum.inr (Sum.inr ())) fT := by
  subst h
  exact B

/-- **An `𝒪`-integral comparison carried from the genuine source to the doubly re-based source**,
with the same target, unit and slots. Definition. -/
def transportAtO
    (hdet : signEval (O := Lam) (sgnChar x) (altDet W * altDet (constFull (N := N) P)) = 1)
    {Et Ot : Type} [Fintype Et] [Fintype Ot] [DecidableEq Et] [DecidableEq Ot]
    {Ct : BasedCx (FractionRing OO) Et Ot} {σt : Et ≃ Ot} {ε : OOˣ} {cT : Et} {fT : Ot}
    (B : AugmentedBasisComparisonA (algebraMap OO (FractionRing OO)) (augS U hU x src) Ct
      (σFull src.m0 src.m1 src.m2 N) σt ε (Sum.inl (Sum.inr ())) cT (Sum.inr (Sum.inr ())) fT) :
    AugmentedBasisComparisonA (algebraMap OO (FractionRing OO))
      (augS U hU x (rebaseSource (rebaseSourceR src W) P)) Ct
      (σFull src.m0 src.m1 src.m2 N) σt ε (Sum.inl (Sum.inr ())) cT (Sum.inr (Sum.inr ())) fT := by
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
  have hf : (ibcToO (carryBasis src W P U hU x)).factor = 1 := by
    rw [ibcToO_factor, carryBasis_factor src W P U hU x hdet, map_one]
  have B1 := AugmentedBasisComparisonA.ofRebase B (ibcToO (carryBasis src W P U hU x)) hf
    (map_unitRow hrow.1) (map_unitRow hrow.2) (map_unitCol hcol.1) (map_unitCol hcol.2)
  rw [ibcToO_toField, carryBasis_rebase] at B1
  exact augCongrSrcO U hU x (rebaseSource_eq_R (rebaseSourceR src W) P).symm B1

end Carry

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport
