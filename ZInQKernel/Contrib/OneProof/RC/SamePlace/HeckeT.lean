import ZInQKernel.Contrib.OneProof.RC.SamePlace.AtkinLehner
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.Theorems.Thm_WeierstrassCurve_card_torsionBy_eq_sq_of_isAlgClosed

/-! # The moduli Hecke sum `X.T` on supersingular pair classes (rc-same-place2, item 3 (a), D6 pieces 1–3)

Let `K` be algebraically closed of characteristic `ell` with `(2 : K) ≠ 0`, and `q` a prime with
`¬ q ∣ N * ell` (so `(q : K) ≠ 0`). For a supersingular pair class `x : ssPoint K ell N`, take the
chosen representative `A := Quot.out x.val`, `E := A.equation`, `C := A.subgroup`. Then
`heckeT K ell N h2k q x` is the sum, over **every** cyclic subgroup `D` of order `q` of `E(K)`
(`CyclicSubgroups E(K) q`), of `of` the class of `(E.cyclicQuotientCurve D q, g_D(C))`, where
`g_D` is the seam of the chosen separable seam `SepSeam.choose q` at `H := D` (rc-same-place1).
Each `D` counts once: multiplicities are kept (repetitions of a neighbour class are retained,
as in `PMAdelic.neighbourMultiset_eq` and the `p+1` terms of `Adelic.hecke`). At every other `q`,
`heckeT … q x := 0`. `heckeT` is built from moduli data only: the actual pair classes, the
vendored Vélu composite and the actual seam maps; it mentions no class-set comparison, no
`levelOrder` and no adelic operator.

* piece 1, `finite_cyclicSubgroups`: every `D` lies in `E[q]`, which has `q²` points (the vendored
  `WeierstrassCurve.card_torsionBy_eq_sq_of_isAlgClosed`), so there are finitely many `D`; the
  sum is over `Finset.univ` of `Fintype.ofFinite` (never `finsum`);
* piece 2, `cyclic_map_of_coprime`: `g_D(C)` is cyclic of order `N` when `q ∤ N`: `ker g_D = D`
  meets `C` trivially (coprime orders), so `g_D` is injective on `C`;
* piece 3, `heckeEnhanced_isSupersingular`: the target is supersingular, by
  `torsionBy_eq_bot_of_surjective` with `SepSeam.surjective`, as in
  `sigmaEnhanced_isSupersingular`.

Seam independence of each term (D6 piece 4) and the `q + 1` count (piece 5) are rc-same-place3's.

Provenance: on the spot (c), apart from two blocks adapted from AtkinLehner.lean (provenance lines above them). The manuscript asserts that the good Hecke correspondences extend
(tex 8479) and prints the neighbour sum (tex 8480–8487, 9042, 9067–9071, 2515–2520); a moduli
`T_q` on pairs, the supersingularity of `q`-isogenous curves, a definition of "p-neighbor"
(tex 8483) and the multiplicity convention of that sum are not printed. Sketch of piece 2: if
`x ∈ C` and `g_D x = 0`, then `x ∈ D`, so the order of `x` divides `q` and `N`, hence is `1`.
Sketch of piece 3: as for σ_Q, a surjection with kernel of order prime to `ell` carries trivial
`ell`-torsion to trivial `ell`-torsion. -/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace ZInQ.Manuscript.RC.SamePlace

open AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.ModelLevels

/-! ### Piece 2: the image of a cyclic subgroup of coprime order -/

section Group

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- **A cyclic subgroup of order `N` maps to a cyclic subgroup of order `N`** under a map whose
kernel has order prime to `N`. -/
theorem cyclic_map_of_coprime (g : A →+ B) {q N : ℕ} (hker : Nat.card g.ker = q)
    (hcop : q.Coprime N) (C : AddSubgroup A) (hC : IsAddCyclic C ∧ Nat.card C = N) :
    IsAddCyclic (C.map g) ∧ Nat.card (C.map g) = N := by
  let φ : C →+ B := g.comp C.subtype
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hk : (x : A) ∈ g.ker := hx
    have h1 : addOrderOf (x : A) ∣ q := by
      apply addOrderOf_dvd_of_nsmul_eq_zero
      have := card_nsmul_eq_zero' (G := g.ker) (x := ⟨x, hk⟩)
      rw [hker] at this
      exact congrArg Subtype.val this
    have h2 : addOrderOf (x : A) ∣ N := by
      apply addOrderOf_dvd_of_nsmul_eq_zero
      have := card_nsmul_eq_zero' (G := C) (x := x)
      rw [hC.2] at this
      exact congrArg Subtype.val this
    have h3 : addOrderOf (x : A) = 1 := Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd h1 h2)
    exact Subtype.ext (AddMonoid.addOrderOf_eq_one_iff.mp h3)
  have hr : φ.range = C.map g := by
    rw [AddMonoidHom.range_comp, AddSubgroup.range_subtype]
  let e : C ≃+ C.map g := (AddMonoidHom.ofInjective hφ).trans (AddEquiv.addSubgroupCongr hr)
  haveI := hC.1
  exact ⟨isAddCyclic_of_surjective e.toAddMonoidHom e.surjective,
    (Nat.card_congr e.toEquiv).symm.trans hC.2⟩

end Group

variable {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K]

/-! ### Piece 1: finitely many cyclic subgroups of order `n` -/

/-- **Finitely many cyclic subgroups of order `n`** of `E(K)` when `(n : K) ≠ 0` and
`(2 : K) ≠ 0`: each lies in `E[n]`, which has `n²` points (vendored
`WeierstrassCurve.card_torsionBy_eq_sq_of_isAlgClosed`). -/
theorem finite_cyclicSubgroups (E : WeierstrassCurve K) [E.IsElliptic] {n : ℕ}
    (hn : (n : K) ≠ 0) (h2 : (2 : K) ≠ 0) : Finite (CyclicSubgroups E.toAffine.Point n) := by
  let T := Submodule.torsionBy ℤ E.toAffine.Point (n : ℤ)
  have hn0 : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  have hT : Nat.card T = n ^ 2 := E.card_torsionBy_eq_sq_of_isAlgClosed hn h2
  haveI : Finite T := Nat.finite_of_card_ne_zero (by rw [hT]; exact pow_ne_zero 2 hn0)
  have hmem : ∀ D : CyclicSubgroups E.toAffine.Point n, ∀ x ∈ D.1, x ∈ T := by
    intro D x hx
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
    have := card_nsmul_eq_zero' (G := D.1) (x := ⟨x, hx⟩)
    rw [D.2.2] at this
    exact congrArg Subtype.val this
  let f : CyclicSubgroups E.toAffine.Point n → Set T := fun D => {t | (t : E.toAffine.Point) ∈ D.1}
  refine Finite.of_injective f fun D D' h => Subtype.ext (AddSubgroup.ext fun x => ?_)
  constructor
  · intro hx
    have : (⟨x, hmem D x hx⟩ : T) ∈ f D := hx
    rw [h] at this
    exact this
  · intro hx
    have : (⟨x, hmem D' x hx⟩ : T) ∈ f D' := hx
    rw [← h] at this
    exact this

/-! ### The Hecke term of a cyclic subgroup -/

omit [DecidableEq K] [IsAlgClosed K] in
/-- For a prime `q` with `(q : K) ≠ 0`, every prime divisor of `q` is nonzero in `K` (the
`hchar` input of `SepSeam.choose`). -/
theorem prime_dvd_cast_ne_zero {q : ℕ} (hq : q.Prime) (hqk : (q : K) ≠ 0) :
    ∀ l : ℕ, l.Prime → l ∣ q → (l : K) ≠ 0 := by
  intro l hl hlq
  rw [(Nat.prime_dvd_prime_iff_eq hl hq).mp hlq]
  exact hqk

/-- The chosen separable seam at a cyclic subgroup `D` of order `q`. -/
def heckeSeam {q : ℕ} (hq : q.Prime) (hqk : (q : K) ≠ 0) {N : ℕ} (A : EnhancedCurve K N)
    (D : CyclicSubgroups A.equation.toAffine.Point q) :
    letI := A.elliptic
    SepSeam A.equation D.1 q :=
  letI := A.elliptic
  SepSeam.choose q hq.ne_zero (prime_dvd_cast_ne_zero hq hqk) A.equation D.1 D.2

/-- **The Hecke term of `D`**: the enhanced curve `(E.cyclicQuotientCurve D q, g_D(C))` for the
chosen separable seam `g_D` at `D` (cyclic of order `N` by `cyclic_map_of_coprime`). -/
def heckeEnhanced {q : ℕ} (hq : q.Prime) (hqk : (q : K) ≠ 0) {N : ℕ} (hqN : ¬ q ∣ N)
    (A : EnhancedCurve K N) (D : CyclicSubgroups A.equation.toAffine.Point q) :
    EnhancedCurve K N :=
  letI := A.elliptic
  ⟨_, (heckeSeam hq hqk A D).elliptic,
    ⟨A.subgroup.1.map (heckeSeam hq hqk A D).g,
      cyclic_map_of_coprime (heckeSeam hq hqk A D).g
        (by rw [(heckeSeam hq hqk A D).ker]; exact D.2.2)
        ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqN) A.subgroup.1 A.subgroup.2⟩⟩

/-! ### Piece 3: the target is supersingular -/
-- Adapted from `sigmaEnhanced_isSupersingular` (ZInQKernel/Contrib/OneProof/RC/SamePlace/AtkinLehner.lean:224-238, base d87894014), with `heckeSeam` for `atkinSeam` and `q` for `Q`.
theorem heckeEnhanced_isSupersingular (ell : ℕ) [Fact ell.Prime] [CharP K ell]
    {q : ℕ} (hq : q.Prime) (hqk : (q : K) ≠ 0) {N : ℕ} (hqN : ¬ q ∣ N)
    (A : EnhancedCurve K N) (D : CyclicSubgroups A.equation.toAffine.Point q)
    (hA : EnhancedCurve.IsSupersingular ell A) :
    EnhancedCurve.IsSupersingular ell (heckeEnhanced hq hqk hqN A D) := by
  letI := A.elliptic
  let S := heckeSeam hq hqk A D
  letI := S.elliptic
  have hcop : q.Coprime ell := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr fun hd => hqk ?_)
    exact (CharP.cast_eq_zero_iff K ell q).mpr hd
  have hker : Nat.card S.g.ker = q := by
    rw [S.ker]
    exact D.2.2
  exact torsionBy_eq_bot_of_surjective S.g (S.surjective ell hcop) hker hcop hA

/-! ### The Hecke sum -/
-- The body of `out_isSupersingular` is adapted from `sigmaAt_isSupersingular` (ZInQKernel/Contrib/OneProof/RC/SamePlace/AtkinLehner.lean:246-248, base d87894014), with `x.1` for `x`.
omit [IsAlgClosed K] in
/-- The supersingularity of the chosen representative of a supersingular class. -/
theorem out_isSupersingular (ell : ℕ) {N : ℕ} (x : ssPoint K ell N) :
    EnhancedCurve.IsSupersingular ell (Quot.out x.1) := by
  have hx := x.2
  have : (Quot.mk _ (Quot.out x.1) : PairClasses K N) = x.1 := Quot.out_eq x.1
  rw [← this] at hx
  exact hx

/-- **The Hecke term at `D`** on supersingular classes: the class of
`(E.cyclicQuotientCurve D q, g_D(C))` for `(E, C) = Quot.out x`. -/
def heckeTerm (ell : ℕ) [Fact ell.Prime] [CharP K ell] {N q : ℕ} (hq : q.Prime)
    (hqk : (q : K) ≠ 0) (hqN : ¬ q ∣ N) (x : ssPoint K ell N)
    (D : CyclicSubgroups (Quot.out x.1).equation.toAffine.Point q) : ssPoint K ell N :=
  ⟨Quot.mk _ (heckeEnhanced hq hqk hqN (Quot.out x.1) D),
    heckeEnhanced_isSupersingular ell hq hqk hqN _ D (out_isSupersingular ell x)⟩

/-- **The Hecke sum at a good prime `q`**: the sum over every cyclic subgroup `D` of order `q` of
`E(K)`, `(E, C) = Quot.out x`, of `of (heckeTerm … D)`, multiplicities kept. -/
def heckeSum (ell : ℕ) [Fact ell.Prime] [CharP K ell] {N q : ℕ} (hq : q.Prime)
    (hqk : (q : K) ≠ 0) (hqN : ¬ q ∣ N) (h2k : (2 : K) ≠ 0) (x : ssPoint K ell N) :
    FreeAbelianGroup (ssPoint K ell N) :=
  letI := (Quot.out x.1).elliptic
  haveI := finite_cyclicSubgroups (Quot.out x.1).equation hqk h2k
  letI := Fintype.ofFinite (CyclicSubgroups (Quot.out x.1).equation.toAffine.Point q)
  ∑ D : CyclicSubgroups (Quot.out x.1).equation.toAffine.Point q,
    FreeAbelianGroup.of (heckeTerm ell hq hqk hqN x D)

omit [DecidableEq K] [IsAlgClosed K] in
/-- `(q : K) ≠ 0` for a prime `q` with `¬ q ∣ N * ell` in characteristic `ell`. -/
theorem cast_ne_zero_of_not_dvd (ell : ℕ) [Fact ell.Prime] [CharP K ell] {N q : ℕ}
    (hq : q.Prime) (hgood : ¬ q ∣ N * ell) : (q : K) ≠ 0 := by
  intro h0
  have hd : ell ∣ q := (CharP.cast_eq_zero_iff K ell q).mp h0
  have he : ell = q := (Nat.prime_dvd_prime_iff_eq Fact.out hq).mp hd
  exact hgood (he ▸ dvd_mul_left ell N)

theorem not_dvd_left_of_not_dvd_mul {N q ell : ℕ} (hgood : ¬ q ∣ N * ell) : ¬ q ∣ N :=
  fun h => hgood (h.mul_right ell)

variable (K) in
/-- **The moduli Hecke operator `X.T`** on the supersingular pair classes (total in `q`): for `q`
prime with `¬ q ∣ N * ell` it is `heckeSum` (the sum over every cyclic subgroup of order `q` of
the chosen representative, through the chosen separable seams, multiplicities kept), and `0`
at every other `q`. The consumers read only the good indices: `PMAdelic.OperatorComparison.hecke`
(at primes with `¬ p ∣ N * ell`) and, through the adapter, `Relations.hecke` and
`HeckePacket.divisor_eq` (see `coarseFibre`). Built from the actual pair classes, the vendored
Vélu composite and the chosen seam maps only. -/
def heckeT (ell N : ℕ) [Fact ell.Prime] [CharP K ell] (h2k : (2 : K) ≠ 0) (q : ℕ)
    (x : ssPoint K ell N) : FreeAbelianGroup (ssPoint K ell N) :=
  if h : q.Prime ∧ ¬ q ∣ N * ell then
    heckeSum ell h.1 (cast_ne_zero_of_not_dvd ell h.1 h.2) (not_dvd_left_of_not_dvd_mul h.2) h2k x
  else 0

/-- `heckeT` at a good prime is the Hecke sum. -/
theorem heckeT_of_good (ell N : ℕ) [Fact ell.Prime] [CharP K ell] (h2k : (2 : K) ≠ 0) {q : ℕ}
    (hq : q.Prime) (hgood : ¬ q ∣ N * ell) (x : ssPoint K ell N) :
    heckeT K ell N h2k q x =
      heckeSum ell hq (cast_ne_zero_of_not_dvd ell hq hgood) (not_dvd_left_of_not_dvd_mul hgood)
        h2k x := by
  exact dite_eq_left_of_eq_true (eq_true ⟨hq, hgood⟩)

/-- `heckeT` vanishes off the good primes. -/
theorem heckeT_of_not_good (ell N : ℕ) [Fact ell.Prime] [CharP K ell] (h2k : (2 : K) ≠ 0)
    {q : ℕ} (h : ¬ (q.Prime ∧ ¬ q ∣ N * ell)) (x : ssPoint K ell N) :
    heckeT K ell N h2k q x = 0 := by
  exact dite_eq_right_of_eq_false (eq_false h)

end ZInQ.Manuscript.RC.SamePlace

#print axioms ZInQ.Manuscript.RC.SamePlace.cyclic_map_of_coprime
#print axioms ZInQ.Manuscript.RC.SamePlace.finite_cyclicSubgroups
#print axioms ZInQ.Manuscript.RC.SamePlace.heckeEnhanced
#print axioms ZInQ.Manuscript.RC.SamePlace.heckeEnhanced_isSupersingular
#print axioms ZInQ.Manuscript.RC.SamePlace.heckeTerm
#print axioms ZInQ.Manuscript.RC.SamePlace.heckeSum
#print axioms ZInQ.Manuscript.RC.SamePlace.heckeT
#print axioms ZInQ.Manuscript.RC.SamePlace.heckeT_of_good
#print axioms ZInQ.Manuscript.RC.SamePlace.heckeT_of_not_good
#print axioms ZInQ.Manuscript.RC.SamePlace.prime_dvd_cast_ne_zero
#print axioms ZInQ.Manuscript.RC.SamePlace.heckeSeam
#print axioms ZInQ.Manuscript.RC.SamePlace.out_isSupersingular
#print axioms ZInQ.Manuscript.RC.SamePlace.cast_ne_zero_of_not_dvd
#print axioms ZInQ.Manuscript.RC.SamePlace.not_dvd_left_of_not_dvd_mul
