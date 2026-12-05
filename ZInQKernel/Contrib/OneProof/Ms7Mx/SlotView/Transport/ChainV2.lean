import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Transport.Final
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.E3V2

/-!
# The transport (T), T2: the chain addresses of the phase-2 package

Manuscript `diophantine_zq.tex`, Lemma 9.7 and Proposition 9.8 (tex 5394–5425, 5509–5530,
5605–5617).

The coordinate source of the phase-2 package (SV2's `E3Gap_coordinateSourceV2`) carries from the
genuine source to the re-based clearing source, address by address, with the same targets, units
and slots, under the pointwise determinant normalization. At a chain view the comparison is main's
old end (`ChainOldEndAt`, integrator ruling (a)); SV2's class-level comparison
`HomotopySourceBasisIdentificationC` carries the same way (for the `𝒪`-fold).

* `ChainOldEndAt.transport`, `HomotopySourceBasisIdentificationC.transport`,
  `HomotopySourceBasisIdentificationV.transport` (definitions);
* **`E3Gap_coordinateSourceV2.transport`** (PROVED).

No binder is strengthened: the statements are generic in the package, the source, the bases and
`Δ`. Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport

open Matrix Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup signEval sgnChar evK)
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.Ms3Clearing
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7E3.Coordinate
open ZInQ.Contrib.OneProof.Ms7Mx.E3

section Addr

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}
  {N : Type} [Fintype N] [DecidableEq N]
  (src : HomotopyFamilySource F.b N)
  (Wb : FullBases (MonoidAlgebra Lam (SignGroup F.b)) src.m0 src.m1 src.m2 N)
  (P : ConstBases (rebaseSourceR src Wb).m0 (rebaseSourceR src Wb).m1 (rebaseSourceR src Wb).m2)

/-- **Main's old end at a chain view, carried to the re-based source.** Definition. -/
def ChainOldEndAt.transport {V : ChainView C D F x U hU}
    (hdet : signEval (O := Lam) (sgnChar x) (altDet Wb * altDet (constFull (N := N) P)) = 1)
    (E : ChainOldEndAt src V) : ChainOldEndAt (rebaseSource (rebaseSourceR src Wb) P) V :=
  ⟨E.Lold, transportAt src Wb P U hU x hdet E.B⟩

/-- **SV2's class-level comparison at a chain view, carried to the re-based source.**
Definition. -/
def HomotopySourceBasisIdentificationC.transport {V : ChainView C D F x U hU}
    (hdet : signEval (O := Lam) (sgnChar x) (altDet Wb * altDet (constFull (N := N) P)) = 1)
    (B : HomotopySourceBasisIdentificationC src V) :
    HomotopySourceBasisIdentificationC (rebaseSource (rebaseSourceR src Wb) P) V :=
  transportAt src Wb P U hU x hdet B

/-- **The view's comparison at a no-chain address, carried to the re-based source.**
Definition. -/
def HomotopySourceBasisIdentificationV.transport {V : View C D F x U hU}
    (hdet : signEval (O := Lam) (sgnChar x) (altDet Wb * altDet (constFull (N := N) P)) = 1)
    (B : HomotopySourceBasisIdentificationV src V) :
    HomotopySourceBasisIdentificationV (rebaseSource (rebaseSourceR src Wb) P) V :=
  ⟨B.1, B.2.1, transportAt src Wb P U hU x hdet B.2.2⟩

end Addr

section Package

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} (pkg : GenuineSelmerPackageV2 W)
  {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F)
  {N : Type} [Fintype N] [DecidableEq N]
  (src : HomotopyFamilySource F.b N)
  (Wb : FullBases (MonoidAlgebra Lam (SignGroup F.b)) src.m0 src.m1 src.m2 N)
  (P : ConstBases (rebaseSourceR src Wb).m0 (rebaseSourceR src Wb).m1 (rebaseSourceR src Wb).m2)
  (Δ : MonoidAlgebra OO (SignGroup F.b))

/-- **(T) at the phase-2 package**: the coordinate source of the genuine source gives that of the
re-based source, under the pointwise normalization. PROVED. -/
theorem E3Gap_coordinateSourceV2.transport
    (hX : E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src)
    (hdet : ∀ x : Addr F.b,
      signEval (O := Lam) (sgnChar x) (altDet Wb * altDet (constFull (N := N) P)) = 1)
    (h : E3Gap_coordinateSourceV2 pkg hF src Δ) :
    E3Gap_coordinateSourceV2 pkg hF (rebaseSource (rebaseSourceR src Wb) P) Δ := by
  intro hadm hh _ x hΔ
  have hB := h hadm hh hX x hΔ
  revert hB
  generalize (pkg.fam Co Ce F hF).addr x = A
  cases A with
  | chain V =>
    rintro ⟨E⟩
    exact ⟨ChainOldEndAt.transport src Wb P (hdet x) E⟩
  | noChain V =>
    rintro ⟨B⟩
    exact ⟨HomotopySourceBasisIdentificationV.transport src Wb P (hdet x) B⟩

end Package

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Transport
