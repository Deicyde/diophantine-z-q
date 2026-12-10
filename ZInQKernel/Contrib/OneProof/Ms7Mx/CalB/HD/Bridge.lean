import ZInQKernel.Contrib.OneProof.Ms7Mx.CalB.HD.SplitDual
import ZInQKernel.Contrib.RC53Assist.CalibrationModel.IntegralReplacement
import ZInQKernel.Contrib.RC53Assist.CalibrationShape.CalibrationDischarge
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Disk.Arith
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Disk.LocalPrints
import ZInQKernel.Contrib.OneProof.RC.Wiring.CalPointKmIdent
import ZInQKernel.Contrib.OneProof.CalibrationLeaf.CheapFields
import ZInQKernel.Contrib.OneProof.RC.CoefModules.Ring

/-!
# `SelDualityPrint` from integral Kummer self-duality and the canonical reduction

For the genuine Kummer data `G`, the finite-level duality `SelDualityPrint G`
(`|selH i 3| = |selH i 0|`, `|selH i 2| = |selH i 1|`) follows from

* the integral central Kummer self-duality `IntegralCentralKummerDuality G hfinite` of the retained
  finite free model `P` (a homotopy equivalence `P ≃ Hom(P, ℤ₂)[−3]`), and
* `hreduce`: the canonical coefficient reduction `A_i ⊗ C_K → selCx (centralKummerSelData … i)` is a
  quasi-isomorphism for `i ≠ 0`.

Route: `selH i n ≅ Hⁿ(A_i ⊗ P)` (`hreduce`, `retainedCentral_fibre_quasiIso_iff`);
`Hⁿ(A_i ⊗ P) ≅ Hⁿ(A_i ⊗ P^∨[−3])` (`scalarHomotopyEquiv`); `P` is the split complex of its
elementary (Smith) normal form, whose disk maps are diagonal, so `card_dual_reduced` gives
`|Hⁿ(A_i ⊗ P^∨[−3])| = |H^{3−n}(A_i ⊗ P)|`. For `i = 0`, `A_0 = 0`.

* `card_selH_reflect`: `|selH i n| = |selH i (3 − n)|`.
* **`selDualityPrint_of_reduce`**, **`selDualityPrint_of_book`** (the duality from the book
  statements `B` via `CalPoint.bookDuality`, and `hreduce`), **`selDualityPrint_of_bookProps`**
  (`hreduce` discharged by main's PROVED `CalibrationShape.canonicalCentralReductionMap_quasiIso`;
  the only hypothesis is `B`).

Kinds: definitions and PROVED; the only hypotheses are the displayed ones.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalB.HD

open CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom sgn)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (dualCx asDual)
open ZInQ.Manuscript.RC53Assist.CentralSelmer (scalarChangedComplex)
open ZInQ.Contrib.RC53Assist.CalibrationModel
open ZInQ.Contrib.RC53Assist.CalibrationShape (IntegralCentralKummerDuality centralRetainedGCx)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData constRed)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (compactCentralComplex canonicalCentralReductionMap)

/-! ### Transport along degreewise isomorphisms -/

section Transport

variable {R : Type} [CommRing R] {P Q : GCx R} (e : ∀ n, P.X n ≃ₗ[R] Q.X n)
  (he : ∀ (i j : ℤ) (h : i + 1 = j) (x : P.X i), e j (P.d i j h x) = Q.d i j h (e i x))

include he in
/-- Degreewise isomorphisms commuting with the differentials give an isomorphism of complexes. -/
def toCCIsoOf : P.toCC ≅ Q.toCC :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (e n).toModuleIso) (by
    intro i j hij
    have hj : i + 1 = j := hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (Q.toCC.d i j).hom (e i x) = e j ((P.toCC.d i j).hom x)
    refine (GCx.toCC_d_hom Q i j hj (e i x)).trans ?_
    refine Eq.trans ?_ (congrArg (e j) (GCx.toCC_d_hom P i j hj x)).symm
    exact (he i j hj x).symm)

include he in
/-- The same on the termwise duals. -/
def dualIsoOf (m : ℤ) : (dualCx P m).toCC ≅ (dualCx Q m).toCC :=
  HomologicalComplex.Hom.isoOfComponents (fun n => ((e (m - n)).symm.dualMap).toModuleIso) (by
    intro i j hij
    have hj : i + 1 = j := hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (φ : ↑((dualCx P m).X i))
    change ((dualCx Q m).toCC.d i j).hom ((e (m - i)).symm.dualMap φ) =
      (e (m - j)).symm.dualMap (((dualCx P m).toCC.d i j).hom φ)
    refine (GCx.toCC_d_hom (dualCx Q m) i j hj _).trans ?_
    refine Eq.trans ?_ (congrArg (e (m - j)).symm.dualMap
      (GCx.toCC_d_hom (dualCx P m) i j hj φ)).symm
    apply LinearMap.ext
    intro y
    refine (ZInQ.Contrib.CloudB3RC53.SelmerDuality.dualCx_d_apply Q m i j hj _ y).trans ?_
    refine Eq.trans ?_ (ZInQ.Contrib.CloudB3RC53.SelmerDuality.dualCx_d_apply P m i j hj φ
      ((e (m - j)).symm y)).symm
    congr 1
    change (asDual φ) ((e (m - i)).symm (Q.d (m - j) (m - i) _ y)) =
      (asDual φ) (P.d (m - j) (m - i) _ ((e (m - j)).symm y))
    congr 1
    apply (e (m - i)).injective
    rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply])

end Transport

/-! ### The elementary normal form as split data -/

section Elementary

variable {R : Type} [CommRing R] (C : CochainComplex (ModuleCat.{0} R) ℤ)
  (T : ∀ n : ℤ, DiagonalResolution (R := R) (C.homology n))

/-- The elementary normal form as split data: free cores, diagonal disks. -/
abbrev elemData : SplitData R where
  a n := (T n).coreRank
  b n := (T n).relations
  e n := (T (n + 1)).relations
  δ i j h := by
    subst h
    exact (T (i + 1)).diskMap

/-- The retained resolution model is isomorphic, degreewise and compatibly, to the split complex of
its elementary normal form. -/
theorem elem_comm (i j : ℤ) (h : i + 1 = j)
    (x : (resolutionGCx C (fun n => (T n).toFreeResolution)).X i) :
    elementaryCoordinates C T j ((resolutionGCx C (fun n => (T n).toFreeResolution)).d i j h x) =
      (splitGCx (elemData C T)).d i j h (elementaryCoordinates C T i x) := by
  subst h
  refine (congrArg (elementaryCoordinates C T (i + 1))
    (GCx.toCC_d_hom (resolutionGCx C (fun n => (T n).toFreeResolution)) i (i + 1) rfl x)).symm.trans ?_
  exact elementaryCoordinates_differential C T i x

/-- The disk matrices of the elementary data are diagonal. -/
theorem toMatrix'_elemData_δ (i : ℤ) :
    LinearMap.toMatrix' ((elemData C T).δ i (i + 1) rfl) = Matrix.diagonal (T (i + 1)).coefficient := by
  change LinearMap.toMatrix' (T (i + 1)).diskMap = _
  rw [← (T (i + 1)).diskMatrix]
  exact LinearMap.toMatrix'_toLin' _

theorem elem_hsq {S : Type} [CommRing S] [Finite S] (φ : R →+* S) (k l : ℤ) (h : k + 1 = l) :
    Nat.card (LinearMap.ker (((elemData C T).map φ).δ k l h)) =
      Nat.card ((Fin ((elemData C T).b l) → S) ⧸ LinearMap.range (((elemData C T).map φ).δ k l h)) := by
  subst h
  exact ZInQ.Contrib.RC53Assist.Calibration.card_ker_eq_card_coker _

theorem elem_hker {S : Type} [CommRing S] (φ : R →+* S) (k l : ℤ) (h : k + 1 = l) :
    Nat.card (LinearMap.ker
      ((LinearMap.toMatrix' ((elemData C T).δ k l h)).transpose.map φ).mulVecLin) =
      Nat.card (LinearMap.ker (((elemData C T).map φ).δ k l h)) := by
  subst h
  change Nat.card (LinearMap.ker
      ((LinearMap.toMatrix' ((elemData C T).δ k (k + 1) rfl)).transpose.map φ).mulVecLin) =
    Nat.card (LinearMap.ker ((LinearMap.toMatrix' ((elemData C T).δ k (k + 1) rfl)).map φ).mulVecLin)
  rw [toMatrix'_elemData_δ, Matrix.diagonal_transpose]

theorem elem_hcok {S : Type} [CommRing S] (φ : R →+* S) (k l : ℤ) (h : k + 1 = l) :
    Nat.card ((Fin ((elemData C T).e k) → S) ⧸ LinearMap.range
      ((LinearMap.toMatrix' ((elemData C T).δ k l h)).transpose.map φ).mulVecLin) =
      Nat.card ((Fin ((elemData C T).b l) → S) ⧸ LinearMap.range (((elemData C T).map φ).δ k l h)) := by
  subst h
  change Nat.card ((Fin ((elemData C T).e k) → S) ⧸ LinearMap.range
      ((LinearMap.toMatrix' ((elemData C T).δ k (k + 1) rfl)).transpose.map φ).mulVecLin) =
    Nat.card ((Fin ((elemData C T).e k) → S) ⧸ LinearMap.range
      ((LinearMap.toMatrix' ((elemData C T).δ k (k + 1) rfl)).map φ).mulVecLin)
  rw [toMatrix'_elemData_δ, Matrix.diagonal_transpose]

/-- **Reflection of reduced orders for the retained resolution model**, from a homotopy
self-duality. -/
theorem card_reflect_of_selfDual {S : Type} [CommRing S] [Finite S] (φ : R →+* S)
    (e : HomotopyEquiv (resolutionGCx C (fun n => (T n).toFreeResolution)).toCC
      (dualCx (resolutionGCx C (fun n => (T n).toFreeResolution)) 3).toCC) (n : ℤ) :
    Nat.card ((scalarChangedComplex φ
        (resolutionGCx C (fun n => (T n).toFreeResolution)).toCC).homology n) =
      Nat.card ((scalarChangedComplex φ
        (resolutionGCx C (fun n => (T n).toFreeResolution)).toCC).homology (3 - n)) := by
  let F := (ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)
  have he := scalarHomotopyEquiv φ e
  have : QuasiIso he.hom := he.quasiIso_hom
  rw [Nat.card_congr (asIso (HomologicalComplex.homologyMap he.hom n)).toLinearEquiv.toEquiv,
    Nat.card_congr (HomologicalComplex.homologyMapIso
      (F.mapIso (dualIsoOf (P := resolutionGCx C (fun n => (T n).toFreeResolution))
        (Q := splitGCx (elemData C T)) (fun n => elementaryCoordinates C T n) (elem_comm C T) 3))
        n).toLinearEquiv.toEquiv,
    Nat.card_congr (HomologicalComplex.homologyMapIso
      (F.mapIso (toCCIsoOf (P := resolutionGCx C (fun n => (T n).toFreeResolution))
        (Q := splitGCx (elemData C T)) (fun n => elementaryCoordinates C T n) (elem_comm C T)))
        (3 - n)).toLinearEquiv.toEquiv]
  exact card_dual_reduced φ (elemData C T) (elem_hsq C T φ) (elem_hker C T φ) (elem_hcok C T φ) n

end Elementary

/-! ### The bridge -/

section Bridge

variable {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ} {hZ : ℤ}

/-- The two forms of the finiteness hypothesis agree: `compactCentralComplex G` is, by definition,
the compact Kummer complex of the central twist (main's `compactCentralComplex_eq`, `rfl`). So
the `hfinite` of `CalPoint.bookDuality` is the one `retainedCentral_fibre_quasiIso_iff` takes. -/
theorem compactCentralComplex_eq_kummer (G : GenuineKummerData K E₀ hZ) :
    compactCentralComplex G =
      ZInQ.Manuscript.RC53Assist.CentralKummer.compactKummerComplex G.S
        (ZInQ.Contrib.RC53Assist.CalibrationIntegral.centralCurve G)
        (ZInQ.Contrib.RC53Assist.CalibrationIntegral.centralFullTorsion G) :=
  ZInQ.Contrib.RC53Assist.CalibrationIntegral.compactCentralComplex_eq G

/-- **Reflection of the finite-level orders**: `|selH i n| = |selH i (3 − n)|`. -/
theorem card_selH_reflect (G : GenuineKummerData K E₀ hZ)
    (hfinite : ∀ n : ℤ, Module.Finite ℤ_[2] ((compactCentralComplex G).homology n))
    (hdual : IntegralCentralKummerDuality G hfinite)
    (hreduce : ∀ i : ℕ, i ≠ 0 → QuasiIso (canonicalCentralReductionMap G i)) (i : ℕ) (n : ℤ) :
    Nat.card (G.selH i n) = Nat.card (G.selH i (3 - n)) := by
  by_cases hi : i = 0
  · subst hi
    have := ZInQ.Contrib.OneProof.Ms2Calibration.Disk.acoef_zero_subsingleton
    have h1 := Module.subsingleton (ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef 0) (G.selH 0 n)
    have h2 := Module.subsingleton (ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef 0) (G.selH 0 (3 - n))
    rw [Nat.card_of_subsingleton (0 : G.selH 0 n), Nat.card_of_subsingleton (0 : G.selH 0 (3 - n))]
  · have := ZInQ.Manuscript.RC.CoefModules.acoef_finite i
    obtain ⟨e⟩ := hdual
    have hq := (retainedCentral_fibre_quasiIso_iff G hfinite i).2 (hreduce i hi)
    have hr := fun m : ℤ => Nat.card_congr
      (asIso (HomologicalComplex.homologyMap
        (((ModuleCat.extendScalars (constRed i)).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (retainedCentralComparison G hfinite) ≫ canonicalCentralReductionMap G i) m)).toLinearEquiv.toEquiv
    rw [← hr n, ← hr (3 - n)]
    exact card_reflect_of_selfDual (compactCentralComplex G)
      (chosenPresentations (compactCentralComplex G) hfinite) (constRed i) e n

/-- **`SelDualityPrint` from integral self-duality and the canonical reduction.** -/
theorem selDualityPrint_of_reduce (G : GenuineKummerData K E₀ hZ)
    (hfinite : ∀ n : ℤ, Module.Finite ℤ_[2] ((compactCentralComplex G).homology n))
    (hdual : NumberField.IsTotallyComplex K → IntegralCentralKummerDuality G hfinite)
    (hreduce : ∀ i : ℕ, i ≠ 0 → QuasiIso (canonicalCentralReductionMap G i)) :
    ZInQ.Contrib.OneProof.Ms2Calibration.Disk.SelDualityPrint G := by
  intro hw i
  have hK : NumberField.IsTotallyComplex K := ⟨hw⟩
  have h3 := card_selH_reflect G hfinite (hdual hK) hreduce i 3
  have h2 := card_selH_reflect G hfinite (hdual hK) hreduce i 2
  rw [show (3 : ℤ) - 3 = 0 by norm_num] at h3
  rw [show (3 : ℤ) - 2 = 1 by norm_num] at h2
  exact ⟨h3, h2⟩

/-- **`SelDualityPrint` from the book statements and the canonical reduction**: the integral duality
is `CalPoint.bookDuality` (from `B`), the finiteness `hfinite_of_genuine B G`. -/
theorem selDualityPrint_of_book (B : ZInQ.Manuscript.RC.Wiring.CalibrationBookProps)
    (G : GenuineKummerData K E₀ hZ)
    (hreduce : ∀ i : ℕ, i ≠ 0 → QuasiIso (canonicalCentralReductionMap G i)) :
    ZInQ.Contrib.OneProof.Ms2Calibration.Disk.SelDualityPrint G :=
  selDualityPrint_of_reduce G (ZInQ.Manuscript.RC.CalibrationLeaf.hfinite_of_genuine B G)
    (fun hK => ZInQ.Manuscript.RC.CalPoint.bookDuality G
      (ZInQ.Manuscript.RC.CalibrationLeaf.hfinite_of_genuine B G) B hK
      (ZInQ.Manuscript.RC.CalibrationLeaf.h2_of_genuine G)) hreduce

/-- **`SelDualityPrint` from the book statements alone**: the canonical reduction is a
quasi-isomorphism on main (`CalibrationShape.canonicalCentralReductionMap_quasiIso`, PROVED). -/
theorem selDualityPrint_of_bookProps (B : ZInQ.Manuscript.RC.Wiring.CalibrationBookProps)
    (G : GenuineKummerData K E₀ hZ) :
    ZInQ.Contrib.OneProof.Ms2Calibration.Disk.SelDualityPrint G :=
  selDualityPrint_of_book B G
    (fun i _ => ZInQ.Contrib.RC53Assist.CalibrationShape.canonicalCentralReductionMap_quasiIso G i)

end Bridge

end ZInQ.Contrib.OneProof.Ms7Mx.CalB.HD
