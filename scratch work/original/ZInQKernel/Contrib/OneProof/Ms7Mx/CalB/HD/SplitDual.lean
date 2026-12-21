import ZInQKernel.Contrib.RC53Assist.CalibrationIntegral.IntegralCentralModel
import ZInQKernel.Contrib.CloudB3RC53.SelmerDuality.Dual

/-!
# Split complexes, their termwise duals, and finite-coefficient cohomology orders

A *split complex* has in degree `n` a free core, a free disk target and a free disk source,
`X n = R^{a n} × R^{b n} × R^{e n}`, and differential `d (x, y, z) = (0, δ z, 0)`, where
`δ i j : R^{e i} → R^{b j}` (`i + 1 = j`) is arbitrary. The elementary (Smith) normal form of the
retained integral central model has this shape (`CalibrationModel.elementaryGCx`).

* `splitGCx`: the complex; `card_homology_splitGCx`: over a finite ring,
  `|Hⁿ| = |R^{a n}| · |coker δ_{p,n}| · |ker δ_{n,q}|` for any `p + 1 = n`, `n + 1 = q`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalB.HD

open CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom sgn)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (dualCx asDual)
open ZInQ.Manuscript.RC53Assist.CentralSelmer (scalarChangedComplex)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (homologyEquivOfClass)

/-- **Split data**: the core, disk-target and disk-source ranks in every degree, and the disk maps
`δ i j : R^{e i} → R^{b j}` for `i + 1 = j`. -/
structure SplitData (R : Type) [CommRing R] where
  /-- core rank -/
  a : ℤ → ℕ
  /-- disk-target rank -/
  b : ℤ → ℕ
  /-- disk-source rank -/
  e : ℤ → ℕ
  /-- the disk maps -/
  δ : ∀ i j : ℤ, i + 1 = j → (Fin (e i) → R) →ₗ[R] (Fin (b j) → R)

variable {R : Type} [CommRing R]

namespace SplitData

/-- The underlying type of degree `n`. -/
abbrev T (D : SplitData R) (n : ℤ) : Type :=
  (Fin (D.a n) → R) × (Fin (D.b n) → R) × (Fin (D.e n) → R)

/-- The differential `(x, y, z) ↦ (0, δ z, 0)`. -/
def splitDiff (D : SplitData R) (i j : ℤ) (h : i + 1 = j) : D.T i →ₗ[R] D.T j :=
  (0 : D.T i →ₗ[R] (Fin (D.a j) → R)).prod
    (((D.δ i j h).comp ((LinearMap.snd R _ _).comp (LinearMap.snd R _ _))).prod 0)

@[simp]
theorem splitDiff_apply (D : SplitData R) (i j : ℤ) (h : i + 1 = j) (x : D.T i) :
    D.splitDiff i j h x = (0, D.δ i j h x.2.2, 0) := rfl

end SplitData

/-- **The split complex** of split data. -/
def splitGCx (D : SplitData R) : GCx R where
  X n := ModuleCat.of R (D.T n)
  d := D.splitDiff
  d_d i j k hij hjk x := by
    change D.splitDiff j k hjk (D.splitDiff i j hij x) = 0
    simp

@[simp]
theorem splitGCx_d_apply (D : SplitData R) (i j : ℤ) (h : i + 1 = j) (x : D.T i) :
    (splitGCx D).d i j h x = (0, D.δ i j h x.2.2, 0) := rfl

/-- The cochain-complex differential of a split complex. -/
theorem toCC_d_split (D : SplitData R) (i j : ℤ) (h : i + 1 = j) (x : D.T i) :
    ((splitGCx D).toCC.d i j).hom x = ((0, D.δ i j h x.2.2, 0) : D.T j) :=
  GCx.toCC_d_hom (splitGCx D) i j h x

/-- The cycle-class map of the split complex in degree `n`. -/
def splitClass (D : SplitData R) (p n q : ℤ) (hq : n + 1 = q) :
    LinearMap.ker ((splitGCx D).toCC.sc' p n q).g.hom →ₗ[R]
      ((Fin (D.a n) → R) × ((Fin (D.b n) → R) ⧸ LinearMap.range (D.δ (n - 1) n (by omega))) ×
        LinearMap.ker (D.δ n q hq)) where
  toFun c := (c.1.1, Submodule.Quotient.mk c.1.2.1, ⟨c.1.2.2, by
    have h := c.2
    change ((splitGCx D).toCC.d n q).hom c.1 = 0 at h
    have h' := (toCC_d_split D n q hq c.1).symm.trans h
    exact congrArg (fun y : D.T q => y.2.1) h'⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Cohomology of a split complex**: `Hⁿ ≅ R^{a n} × coker δ_{n−1,n} × ker δ_{n,q}`. -/
def splitHomologyEquiv (D : SplitData R) (n q : ℤ) (hq : n + 1 = q) :
    (splitGCx D).toCC.homology n ≃ₗ[R]
      ((Fin (D.a n) → R) × ((Fin (D.b n) → R) ⧸ LinearMap.range (D.δ (n - 1) n (by omega))) ×
        LinearMap.ker (D.δ n q hq)) := by
  apply homologyEquivOfClass _ (n - 1) n q (by simp) (by simp; omega) (splitClass D (n - 1) n q hq)
  · rintro ⟨u, v, w⟩
    obtain ⟨v', rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine ⟨⟨(u, v', w.1), ?_⟩, rfl⟩
    change ((splitGCx D).toCC.d n q).hom (u, v', w.1) = 0
    refine (toCC_d_split D n q hq (u, v', w.1)).trans ?_
    have hw : D.δ n q hq w.1 = 0 := w.2
    change ((0, D.δ n q hq w.1, 0) : D.T q) = 0
    rw [hw]
    rfl
  · ext c
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨x, rfl⟩
      have hx : ((splitGCx D).toCC.d (n - 1) n).hom x = (0, D.δ (n - 1) n (by omega) x.2.2, 0) :=
        toCC_d_split D (n - 1) n (by omega) x
      apply Prod.ext
      · change (((splitGCx D).toCC.d (n - 1) n).hom x).1 = 0
        rw [hx]
      · apply Prod.ext
        · change (Submodule.Quotient.mk (((splitGCx D).toCC.d (n - 1) n).hom x).2.1 :
            (Fin (D.b n) → R) ⧸ LinearMap.range (D.δ (n - 1) n (by omega))) = 0
          rw [hx]
          exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x.2.2, rfl⟩
        · apply Subtype.ext
          change (((splitGCx D).toCC.d (n - 1) n).hom x).2.2 = 0
          rw [hx]
    · intro hc
      have h0 : c.1.1 = 0 := congrArg Prod.fst hc
      have h2 : (Submodule.Quotient.mk c.1.2.1 :
          (Fin (D.b n) → R) ⧸ LinearMap.range (D.δ (n - 1) n (by omega))) = 0 :=
        congrArg (fun y => y.2.1) hc
      have h3 : c.1.2.2 = 0 := congrArg (fun y => (y.2.2 : Fin (D.e n) → R)) hc
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h2
      refine ⟨(0, 0, y), ?_⟩
      apply Subtype.ext
      change ((splitGCx D).toCC.d (n - 1) n).hom (0, 0, y) = c.1
      refine (toCC_d_split D (n - 1) n (by omega) (0, 0, y)).trans ?_
      exact Prod.ext h0.symm (Prod.ext hy h3.symm)

/-- **Orders of split cohomology over a finite ring**, at any adjacent indices. -/
theorem card_homology_splitGCx [Finite R] (D : SplitData R) (p n q : ℤ) (hp : p + 1 = n)
    (hq : n + 1 = q) :
    Nat.card ((splitGCx D).toCC.homology n) =
      Nat.card (Fin (D.a n) → R) * (Nat.card ((Fin (D.b n) → R) ⧸ LinearMap.range (D.δ p n hp)) *
        Nat.card (LinearMap.ker (D.δ n q hq))) := by
  obtain rfl : p = n - 1 := by omega
  rw [Nat.card_congr (splitHomologyEquiv D n q hq).toEquiv, Nat.card_prod, Nat.card_prod]

/-! ### Coefficient extension -/

namespace SplitData

/-- Coefficient extension of split data: the disk maps act by their reduced matrices. -/
abbrev map {S : Type} [CommRing S] (φ : R →+* S) (D : SplitData R) : SplitData S where
  a := D.a
  b := D.b
  e := D.e
  δ i j h := ((LinearMap.toMatrix' (D.δ i j h)).map φ).mulVecLin

end SplitData

/-- Reduction of a rectangular matrix on a pure coefficient tensor. -/
theorem map_mulVecLin_scalar {S : Type} [CommRing S] {m k : ℕ} (φ : R →+* S)
    (B : Matrix (Fin m) (Fin k) R) (x : Fin k → R) (s : S) :
    ((B.map φ).mulVecLin fun j => φ (x j) * s) = fun j => φ (B.mulVecLin x j) * s := by
  funext j
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    map_sum, map_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Degreewise coordinates of the coefficient extension of a split complex. -/
def splitBCEquiv {S : Type} [CommRing S] (φ : R →+* S) (D : SplitData R) (n : ℤ) :
    (scalarChangedComplex φ (splitGCx D).toCC).X n ≃ₗ[S] (D.map φ).T n := by
  letI : Algebra R S := φ.toAlgebra
  exact (TensorProduct.prodRight R S S _ _).trans
    ((TensorProduct.piScalarRight R S S (Fin (D.a n))).prodCongr
      ((TensorProduct.prodRight R S S _ _).trans
        ((TensorProduct.piScalarRight R S S (Fin (D.b n))).prodCongr
          (TensorProduct.piScalarRight R S S (Fin (D.e n))))))

theorem splitBCEquiv_tmul {S : Type} [CommRing S] (φ : R →+* S) (D : SplitData R) (n : ℤ)
    (s : S) (x : D.T n) :
    splitBCEquiv φ D n (s ⊗ₜ[R] x) =
      ((fun c => φ (x.1 c) * s, fun t => φ (x.2.1 t) * s, fun u => φ (x.2.2 u) * s) :
        (D.map φ).T n) := by
  obtain ⟨x1, x2, x3⟩ := x
  rfl

/-- **Coefficient extension of a split complex is the split complex of the reduced data.** -/
def splitBCIso {S : Type} [CommRing S] (φ : R →+* S) (D : SplitData R) :
    scalarChangedComplex φ (splitGCx D).toCC ≅ (splitGCx (D.map φ)).toCC := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n => (splitBCEquiv φ D n).toModuleIso) ?_
  intro i j hij
  have hj : i + 1 = j := hij
  subst hj
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul s x =>
    let s₀ : S := s
    change ((splitGCx (D.map φ)).toCC.d i (i + 1)).hom (splitBCEquiv φ D i (s ⊗ₜ[R] x)) =
      splitBCEquiv φ D (i + 1) (s ⊗ₜ[R] ((splitGCx D).toCC.d i (i + 1)).hom x)
    refine (toCC_d_split (D.map φ) i (i + 1) rfl _).trans ?_
    have e := congrArg (fun y : D.T (i + 1) => splitBCEquiv φ D (i + 1) (s ⊗ₜ[R] y))
      (toCC_d_split D i (i + 1) rfl x)
    refine Eq.trans ?_ e.symm
    have key : ((LinearMap.toMatrix' (D.δ i (i + 1) rfl)).map φ).mulVecLin
        (fun u => φ ((x : D.T i).2.2 u) * s₀) =
          fun t => φ (D.δ i (i + 1) rfl (x : D.T i).2.2 t) * s₀ := by
      rw [map_mulVecLin_scalar, Matrix.mulVecLin_apply, LinearMap.toMatrix'_mulVec]
    change ((0, ((LinearMap.toMatrix' (D.δ i (i + 1) rfl)).map φ).mulVecLin
        (fun u => φ ((x : D.T i).2.2 u) * s₀), 0) : (D.map φ).T (i + 1)) =
      ((fun c => φ ((0 : Fin (D.a (i + 1)) → R) c) * s₀,
        fun t => φ (D.δ i (i + 1) rfl (x : D.T i).2.2 t) * s₀,
        fun u => φ ((0 : Fin (D.e (i + 1)) → R) u) * s₀) : (D.map φ).T (i + 1))
    rw [key]
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;>
      · funext c
        show (0 : S) = φ 0 * s₀
        rw [map_zero, zero_mul]
  | add x y hx hy =>
    have h1 := map_add (((splitBCEquiv φ D i).toModuleIso.hom ≫
      (splitGCx (D.map φ)).toCC.d i (i + 1)).hom) x y
    have h2 := map_add (((scalarChangedComplex φ (splitGCx D).toCC).d i (i + 1) ≫
      (splitBCEquiv φ D (i + 1)).toModuleIso.hom).hom) x y
    exact h1.trans ((congrArg₂ (· + ·) hx hy).trans h2.symm)

/-! ### Termwise duals -/

/-- A linear form on `R^k` is the sum of its values on the standard basis. -/
theorem form_eq_sum {k : ℕ} (f : (Fin k → R) →ₗ[R] R) (y : Fin k → R) :
    f y = ∑ t, y t * f (Pi.single t 1) := by
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [show (Pi.single t (y t) : Fin k → R) = y t • Pi.single t 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

namespace SplitData

/-- **The dual split data** `Hom(−, R)[−m]`: cores and the two disk slots swap their roles, and
the disk maps are the signed transposes. -/
abbrev dual (D : SplitData R) (m : ℤ) : SplitData R where
  a n := D.a (m - n)
  b n := D.e (m - n)
  e n := D.b (m - n)
  δ i j h := (-(sgn i)) • ((LinearMap.toMatrix' (D.δ (m - j) (m - i) (by omega))).transpose).mulVecLin

/-- The linear form with coordinates `w` on the three summands. -/
def form (D : SplitData R) (k : ℤ)
    (w : (Fin (D.a k) → R) × (Fin (D.e k) → R) × (Fin (D.b k) → R)) : Module.Dual R (D.T k) where
  toFun x := w.1 ⬝ᵥ x.1 + w.2.2 ⬝ᵥ x.2.1 + w.2.1 ⬝ᵥ x.2.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]
    ring
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul, RingHom.id_apply]
    ring

/-- Coordinates of a linear form on a split term. -/
def dualCoord (D : SplitData R) (k : ℤ) :
    Module.Dual R (D.T k) ≃ₗ[R] ((Fin (D.a k) → R) × (Fin (D.e k) → R) × (Fin (D.b k) → R)) where
  toFun f := (fun c => f (Pi.single c 1, 0, 0), fun u => f (0, 0, Pi.single u 1),
    fun t => f (0, Pi.single t 1, 0))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := D.form k
  left_inv f := by
    refine LinearMap.prod_ext ?_ (LinearMap.prod_ext ?_ ?_) <;>
      refine LinearMap.pi_ext fun c r => ?_
    · change (fun c => f (Pi.single c 1, 0, 0)) ⬝ᵥ Pi.single c r + _ ⬝ᵥ 0 + _ ⬝ᵥ 0 =
        f (Pi.single c r, 0, 0)
      rw [dotProduct_single, dotProduct_zero, dotProduct_zero, add_zero, add_zero,
        show ((Pi.single c r, 0, 0) : D.T k) = r • (Pi.single c 1, 0, 0) by
          simp [← Pi.single_smul], map_smul, smul_eq_mul, mul_comm]
    · change _ ⬝ᵥ 0 + (fun t => f (0, Pi.single t 1, 0)) ⬝ᵥ Pi.single c r + _ ⬝ᵥ 0 =
        f (0, Pi.single c r, 0)
      rw [dotProduct_single, dotProduct_zero, dotProduct_zero, add_zero, zero_add,
        show ((0, Pi.single c r, 0) : D.T k) = r • (0, Pi.single c 1, 0) by
          simp [← Pi.single_smul], map_smul, smul_eq_mul, mul_comm]
    · change _ ⬝ᵥ 0 + _ ⬝ᵥ 0 + (fun u => f (0, 0, Pi.single u 1)) ⬝ᵥ Pi.single c r =
        f (0, 0, Pi.single c r)
      rw [dotProduct_single, dotProduct_zero, dotProduct_zero, add_zero, zero_add,
        show ((0, 0, Pi.single c r) : D.T k) = r • (0, 0, Pi.single c 1) by
          simp [← Pi.single_smul], map_smul, smul_eq_mul, mul_comm]
  right_inv w := by
    refine Prod.ext (funext fun c => ?_) (Prod.ext (funext fun u => ?_) (funext fun t => ?_))
    · change w.1 ⬝ᵥ Pi.single c 1 + w.2.2 ⬝ᵥ 0 + w.2.1 ⬝ᵥ 0 = w.1 c
      rw [dotProduct_single, dotProduct_zero, dotProduct_zero, mul_one, add_zero, add_zero]
    · change w.1 ⬝ᵥ 0 + w.2.2 ⬝ᵥ 0 + w.2.1 ⬝ᵥ Pi.single u 1 = w.2.1 u
      rw [dotProduct_single, dotProduct_zero, dotProduct_zero, mul_one, add_zero, zero_add]
    · change w.1 ⬝ᵥ 0 + w.2.2 ⬝ᵥ Pi.single t 1 + w.2.1 ⬝ᵥ 0 = w.2.2 t
      rw [dotProduct_single, dotProduct_zero, dotProduct_zero, mul_one, add_zero, zero_add]

end SplitData

/-- **The termwise dual of a split complex is the split complex of the dual data.** -/
def splitDualIso (D : SplitData R) (m : ℤ) :
    (dualCx (splitGCx D) m).toCC ≅ (splitGCx (D.dual m)).toCC := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => (D.dualCoord (m - n)).toModuleIso) ?_
  intro i j hij
  have hj : i + 1 = j := hij
  subst hj
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro (f : ↑((dualCx (splitGCx D) m).X i))
  change ((splitGCx (D.dual m)).toCC.d i (i + 1)).hom (D.dualCoord (m - i) f) =
    D.dualCoord (m - (i + 1)) (((dualCx (splitGCx D) m).toCC.d i (i + 1)).hom f)
  refine (toCC_d_split (D.dual m) i (i + 1) rfl _).trans ?_
  refine Eq.trans ?_ (congrArg (D.dualCoord (m - (i + 1)))
    (GCx.toCC_d_hom (dualCx (splitGCx D) m) i (i + 1) rfl f)).symm
  have hd := ZInQ.Contrib.CloudB3RC53.SelmerDuality.dualCx_d_apply (splitGCx D) m i (i + 1) rfl f
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext c
    change (0 : R) = (asDual ((dualCx (splitGCx D) m).d i (i + 1) rfl f)) (Pi.single c 1, 0, 0)
    refine Eq.trans ?_ (hd _).symm
    have hz : (splitGCx D).d (m - (i + 1)) (m - i) (by omega) (Pi.single c 1, 0, 0) = 0 :=
      Prod.ext rfl (Prod.ext (map_zero (D.δ (m - (i + 1)) (m - i) (by omega))) rfl)
    rw [hz, map_zero, smul_zero]
  · funext u
    refine Eq.trans ?_ (hd (0, 0, Pi.single u 1)).symm
    have hf := form_eq_sum ((asDual f).comp ((LinearMap.inr R _ _).comp (LinearMap.inl R _ _)))
      (D.δ (m - (i + 1)) (m - i) (by omega) (Pi.single u 1))
    show (-(sgn i)) • (∑ t, (LinearMap.toMatrix' (D.δ (m - (i + 1)) (m - i) (by omega))).transpose u t *
        asDual f (0, Pi.single t 1, 0)) =
      (-(sgn i)) • asDual f (0, D.δ (m - (i + 1)) (m - i) (by omega) (Pi.single u 1), 0)
    congr 1
    refine Eq.trans ?_ hf.symm
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
  · funext t
    change (0 : R) = (asDual ((dualCx (splitGCx D) m).d i (i + 1) rfl f)) (0, Pi.single t 1, 0)
    refine Eq.trans ?_ (hd _).symm
    have hz : (splitGCx D).d (m - (i + 1)) (m - i) (by omega) (0, Pi.single t 1, 0) = 0 :=
      Prod.ext rfl (Prod.ext (map_zero (D.δ (m - (i + 1)) (m - i) (by omega))) rfl)
    rw [hz, map_zero, smul_zero]

/-! ### Orders of the reduced dual -/

theorem sgn_cases (i : ℤ) : -(sgn i) = 1 ∨ -(sgn i) = -1 := by
  unfold sgn
  rcases Int.units_eq_one_or i.negOnePow with h | h <;> simp [h]

theorem ker_sgn_smul {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (i : ℤ) (L : M →ₗ[R] N) : LinearMap.ker ((-(sgn i)) • L) = LinearMap.ker L := by
  rcases sgn_cases i with h | h <;> rw [h]
  · rw [one_smul]
  · rw [neg_smul, one_smul, LinearMap.ker_neg]

theorem range_sgn_smul {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (i : ℤ) (L : M →ₗ[R] N) : LinearMap.range ((-(sgn i)) • L) = LinearMap.range L := by
  rcases sgn_cases i with h | h <;> rw [h]
  · rw [one_smul]
  · rw [neg_smul, one_smul, LinearMap.range_neg]

/-- The reduced dual disk maps are the signed reduced transposes. -/
theorem map_dual_δ {S : Type} [CommRing S] (φ : R →+* S) (D : SplitData R) (m i j : ℤ)
    (h : i + 1 = j) :
    ((D.dual m).map φ).δ i j h = (-(sgn i)) •
      ((LinearMap.toMatrix' (D.δ (m - j) (m - i) (by omega))).transpose.map φ).mulVecLin := by
  have h1 : LinearMap.toMatrix' ((D.dual m).δ i j h) =
      (-(sgn i)) • (LinearMap.toMatrix' (D.δ (m - j) (m - i) (by omega))).transpose := by
    change LinearMap.toMatrix' ((-(sgn i)) • Matrix.toLin'
      (LinearMap.toMatrix' (D.δ (m - j) (m - i) (by omega))).transpose) = _
    rw [map_zsmul, LinearMap.toMatrix'_toLin']
  have h2 : ((-(sgn i)) • (LinearMap.toMatrix' (D.δ (m - j) (m - i) (by omega))).transpose).map φ =
      (-(sgn i)) • (LinearMap.toMatrix' (D.δ (m - j) (m - i) (by omega))).transpose.map φ := by
    ext s t
    simp [Matrix.map_apply, Matrix.smul_apply]
  change Matrix.toLin' ((LinearMap.toMatrix' ((D.dual m).δ i j h)).map φ) = _
  rw [h1, h2, map_zsmul]
  rfl

/-- **The reduced dual has the reflected orders**, for split data whose reduced disk maps have
equal kernel and cokernel orders, also after transposition. -/
theorem card_dual_reduced {S : Type} [CommRing S] [Finite S] (φ : R →+* S) (D : SplitData R)
    (hsq : ∀ k l (h : k + 1 = l), Nat.card (LinearMap.ker ((D.map φ).δ k l h)) =
      Nat.card ((Fin (D.b l) → S) ⧸ LinearMap.range ((D.map φ).δ k l h)))
    (hker : ∀ k l (h : k + 1 = l),
      Nat.card (LinearMap.ker ((LinearMap.toMatrix' (D.δ k l h)).transpose.map φ).mulVecLin) =
        Nat.card (LinearMap.ker ((D.map φ).δ k l h)))
    (hcok : ∀ k l (h : k + 1 = l),
      Nat.card ((Fin (D.e k) → S) ⧸
        LinearMap.range ((LinearMap.toMatrix' (D.δ k l h)).transpose.map φ).mulVecLin) =
        Nat.card ((Fin (D.b l) → S) ⧸ LinearMap.range ((D.map φ).δ k l h)))
    (n : ℤ) :
    Nat.card ((scalarChangedComplex φ (dualCx (splitGCx D) 3).toCC).homology n) =
      Nat.card ((scalarChangedComplex φ (splitGCx D).toCC).homology (3 - n)) := by
  rw [Nat.card_congr (HomologicalComplex.homologyMapIso
      ((((ModuleCat.extendScalars φ).mapHomologicalComplex _).mapIso (splitDualIso D 3)) ≪≫
        splitBCIso φ (D.dual 3)) n).toLinearEquiv.toEquiv,
    Nat.card_congr (HomologicalComplex.homologyMapIso (splitBCIso φ D) (3 - n)).toLinearEquiv.toEquiv,
    card_homology_splitGCx ((D.dual 3).map φ) (n - 1) n (n + 1) (by omega) rfl,
    card_homology_splitGCx (D.map φ) (3 - (n + 1)) (3 - n) (3 - (n - 1)) (by omega) (by omega),
    map_dual_δ, map_dual_δ, range_sgn_smul, ker_sgn_smul, hcok, hker,
    hsq (3 - (n + 1)) (3 - n) (by omega), hsq (3 - n) (3 - (n - 1)) (by omega)]
  congr 1
  exact Nat.mul_comm _ _

end ZInQ.Contrib.OneProof.Ms7Mx.CalB.HD
