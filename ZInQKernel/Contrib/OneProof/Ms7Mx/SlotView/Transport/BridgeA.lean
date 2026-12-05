import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.E3O

/-!
# Option A, A3: every `Λ`-integral comparison is an `𝒪`-integral one

The tree's `AugmentedBasisComparison` (`Λ`-integral bases, `Λ`-disks, a `Λ`-unit) read along
`Λ → 𝒪`: the same comparison with `𝒪`-integral bases, `𝒪`-disks and the image unit. So main's
comparison at a chain address gives the `𝒪`-form (`HomotopySourceBasisIdentification.toO`), and the
chain branch of the `𝒪`-coordinate source follows from the `Λ`-one.

* `castIBC`, `castIBC_toField`, `castIBC_factor`, `castIBC_Pe` … (definitions; PROVED);
* **`AugmentedBasisComparison.toO`** (definition);
* **`HomotopySourceBasisIdentification.toO`** (definition; relative non-vacuity of
  `HomotopySourceBasisIdentificationO`).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport

open Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7E3.Coordinate

section Cast

variable {A K : Type*} [CommRing A] [Field K] {φ : A →+* K}
  {E O : Type*} [Fintype E] [Fintype O] [DecidableEq E] [DecidableEq O]

/-- A basis change carried along an equality of based complexes. Definition. -/
def castIBC {Y Y' : BasedCx K E O} (e : Y = Y') (P : IntegralBasisChangeA φ Y) :
    IntegralBasisChangeA φ Y' := e ▸ P

theorem castIBC_rebase {Y Y' : BasedCx K E O} (e : Y = Y') (P : IntegralBasisChangeA φ Y) :
    Y'.rebase (castIBC e P).toField = Y.rebase P.toField := by
  subst e
  rfl

theorem castIBC_factor {Y Y' : BasedCx K E O} (e : Y = Y') (P : IntegralBasisChangeA φ Y) :
    (castIBC e P).factor = P.factor := by
  subst e
  rfl

theorem castIBC_Pe {Y Y' : BasedCx K E O} (e : Y = Y') (P : IntegralBasisChangeA φ Y) :
    (castIBC e P).Pe = P.Pe := by
  subst e
  rfl

theorem castIBC_Qe {Y Y' : BasedCx K E O} (e : Y = Y') (P : IntegralBasisChangeA φ Y) :
    (castIBC e P).Qe = P.Qe := by
  subst e
  rfl

theorem castIBC_Po {Y Y' : BasedCx K E O} (e : Y = Y') (P : IntegralBasisChangeA φ Y) :
    (castIBC e P).Po = P.Po := by
  subst e
  rfl

theorem castIBC_Qo {Y Y' : BasedCx K E O} (e : Y = Y') (P : IntegralBasisChangeA φ Y) :
    (castIBC e P).Qo = P.Qo := by
  subst e
  rfl

end Cast

section ToO

variable {Es Os Et Ot : Type*} [Fintype Es] [Fintype Os] [Fintype Et] [Fintype Ot]
  [DecidableEq Es] [DecidableEq Os] [DecidableEq Et] [DecidableEq Ot]
  {Cs : BasedCx (FractionRing OO) Es Os} {Ct : BasedCx (FractionRing OO) Et Ot}
  {σs : Es ≃ Os} {σt : Et ≃ Ot} {ε : Lambdaˣ} {cS : Es} {cT : Et} {fS : Os} {fT : Ot}

theorem basedMap_lamOO {m n : Type*} [Fintype m] [Fintype n] (D : BasedCx Lambda m n) :
    basedMap (basedMap D (algebraMap Lambda OO)) (algebraMap OO (FractionRing OO)) =
      basedMap D (algebraMap Lambda (FractionRing OO)) :=
  basedMap_comp D (algebraMap Lambda OO) algebraMap_comp_lamOO

/-- **A `Λ`-integral comparison read `𝒪`-integrally.** Definition. -/
def AugmentedBasisComparison.toO
    (B : AugmentedBasisComparison Cs Ct σs σt ε cS cT fS fT) :
    AugmentedBasisComparisonA (algebraMap OO (FractionRing OO)) Cs Ct σs σt
      (Units.map (algebraMap Lambda OO).toMonoidHom ε) cS cT fS fT where
  ns := B.ns
  nt := B.nt
  disksS := basedMap B.disksS (algebraMap Lambda OO)
  disksT := basedMap B.disksT (algebraMap Lambda OO)
  contrS := contractionMap (algebraMap Lambda OO) B.contrS
  contrT := contractionMap (algebraMap Lambda OO) B.contrT
  orientS := B.orientS
  orientT := B.orientT
  eE := B.eE
  eO := B.eO
  bases := castIBC (by rw [basedMap_lamOO]) (ibcToO B.bases)
  hcomplex := by
    rw [castIBC_rebase, ibcToO_toField, B.hcomplex, basedMap_lamOO]
  horient := B.horient
  hfactor := by
    rw [castIBC_factor, ibcToO_factor,
      torsion_basedMap_of_contraction B.disksS (algebraMap Lambda OO) B.contrS B.orientS,
      torsion_basedMap_of_contraction B.disksT (algebraMap Lambda OO) B.contrT B.orientT,
      ← B.hfactor]
    simp only [map_mul, Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe]
  hclassIndex := B.hclassIndex
  hfunctionalIndex := B.hfunctionalIndex
  hclassPe := by rw [castIBC_Pe]; exact map_unitRow B.hclassPe
  hclassQe := by rw [castIBC_Qe]; exact map_unitRow B.hclassQe
  hfunctionalPo := by rw [castIBC_Po]; exact map_unitCol B.hfunctionalPo
  hfunctionalQo := by rw [castIBC_Qo]; exact map_unitCol B.hfunctionalQo

end ToO

section Source

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ Filter.cofinite}
  {N : Type} [Fintype N] [DecidableEq N]

/-- **Main's comparison at a chain address gives the `𝒪`-form** (relative non-vacuity of
`HomotopySourceBasisIdentificationO`). Definition. -/
def HomotopySourceBasisIdentification.toO (src : HomotopyFamilySource F.b N)
    (L : CommonCoordinateLimitSTE C D F x U hU) (B : HomotopySourceBasisIdentification src L) :
    HomotopySourceBasisIdentificationO src L :=
  AugmentedBasisComparison.toO B

end Source

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport
