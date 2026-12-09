import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.Disk
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.ULim

/-!
# Central fibre lane, D: the fixed-size cone package and its U-limit

`ConeRetract R xd yd` (interface agreed with d1, 2026-12-04 02:03Z) is the moving-prime cone of a
chain map `f : X → Y` of four-term complexes of finite free modules over a commutative ring `R`,
given as matrices, together with a homotopy retraction of the cone onto the disk complex
`0 → Q --qd--> Q → 0` (degrees `1, 2`). The cone has `C^k = X^{k+1} ⊕ Y^k` and differential
`[[-xd, 0], [f, yd]]`, with `C^{-1} = X0` and `C^3 = Y3`.

* `ConeRetract.map`: transport along a ring hom (all fields are polynomial matrix identities).
* `ConeRetract.ofSubsingleton`: the package over a zero ring (stage `s = 0`).
* `ConeRetract.stack`: a family of stage packages is a package over the product ring.
* `ConeRetract.ulim`: the `U`-limit, a package over `ℤ_[2]`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open Matrix

section Defs

variable {R : Type*}

/-- Cone differential out of degree `-1`. -/
def coneM1 {X0 X1 Y0 : Type*} [Neg R] (xd0 : Matrix X1 X0 R) (f0 : Matrix Y0 X0 R) :
    Matrix (X1 ⊕ Y0) X0 R := fromRows (-xd0) f0

/-- Cone differential out of degrees `0` and `1`. -/
def coneM {A A' B B' : Type*} [Neg R] [Zero R] (xd : Matrix A' A R) (yd : Matrix B' B R)
    (f : Matrix B' A R) : Matrix (A' ⊕ B') (A ⊕ B) R := fromBlocks (-xd) 0 f yd

/-- Cone differential out of degree `2`. -/
def coneMT {X3 Y2 Y3 : Type*} (yd2 : Matrix Y3 Y2 R) (f3 : Matrix Y3 X3 R) :
    Matrix Y3 (X3 ⊕ Y2) R := fromCols f3 yd2

variable {S : Type*} [Ring R] [Ring S] (φ : R →+* S)

theorem coneM1_map {X0 X1 Y0 : Type*} (xd0 : Matrix X1 X0 R) (f0 : Matrix Y0 X0 R) :
    (coneM1 xd0 f0).map φ = coneM1 (xd0.map φ) (f0.map φ) := by
  rw [coneM1, coneM1, fromRows_map, Matrix.map_neg _ (map_neg φ)]

theorem coneM_map {A A' B B' : Type*} (xd : Matrix A' A R) (yd : Matrix B' B R)
    (f : Matrix B' A R) : (coneM xd yd f).map φ = coneM (xd.map φ) (yd.map φ) (f.map φ) := by
  rw [coneM, coneM, fromBlocks_map, Matrix.map_neg _ (map_neg φ), Matrix.map_zero _ (map_zero φ)]

theorem coneMT_map {X3 Y2 Y3 : Type*} (yd2 : Matrix Y3 Y2 R) (f3 : Matrix Y3 X3 R) :
    (coneMT yd2 f3).map φ = coneMT (yd2.map φ) (f3.map φ) := by
  rw [coneMT, coneMT, fromCols_map]

end Defs

/-- **The fixed-size cone package** (see the module docstring). -/
structure ConeRetract (R : Type*) [CommRing R] (Q : Type*) {X0 X1 X2 X3 Y0 Y1 Y2 Y3 : Type*}
    [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Y0] [Fintype Y1] [Fintype Y2]
    [Fintype Y3] [Fintype Q] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
    [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
    (xd0 : Matrix X1 X0 R) (xd1 : Matrix X2 X1 R) (xd2 : Matrix X3 X2 R)
    (yd0 : Matrix Y1 Y0 R) (yd1 : Matrix Y2 Y1 R) (yd2 : Matrix Y3 Y2 R) where
  /-- The chain map, degreewise. -/
  f0 : Matrix Y0 X0 R
  f1 : Matrix Y1 X1 R
  f2 : Matrix Y2 X2 R
  f3 : Matrix Y3 X3 R
  hf0 : yd0 * f0 = f1 * xd0
  hf1 : yd1 * f1 = f2 * xd1
  hf2 : yd2 * f2 = f3 * xd2
  /-- The disk differential `Q¹ → Q²`. -/
  qd : Matrix Q Q R
  /-- Disks into the cone (degrees `1, 2`). -/
  i1 : Matrix (X2 ⊕ Y1) Q R
  i2 : Matrix (X3 ⊕ Y2) Q R
  /-- The cone onto the disks (degrees `1, 2`). -/
  p1 : Matrix Q (X2 ⊕ Y1) R
  p2 : Matrix Q (X3 ⊕ Y2) R
  /-- The homotopy `C^k → C^{k-1}`, `k = 0, 1, 2, 3`. -/
  h0 : Matrix X0 (X1 ⊕ Y0) R
  h1 : Matrix (X1 ⊕ Y0) (X2 ⊕ Y1) R
  h2 : Matrix (X2 ⊕ Y1) (X3 ⊕ Y2) R
  h3 : Matrix (X3 ⊕ Y2) Y3 R
  hi1 : coneM xd2 yd1 f2 * i1 = i2 * qd
  hi2 : coneMT yd2 f3 * i2 = 0
  hp1 : qd * p1 = p2 * coneM xd2 yd1 f2
  hp0 : p1 * coneM xd1 yd0 f1 = 0
  hpi1 : p1 * i1 = 1
  hpi2 : p2 * i2 = 1
  hh0 : coneM1 xd0 f0 * h0 + h1 * coneM xd1 yd0 f1 = -1
  hh1 : i1 * p1 - 1 = coneM xd1 yd0 f1 * h1 + h2 * coneM xd2 yd1 f2
  hh2 : i2 * p2 - 1 = coneM xd2 yd1 f2 * h2 + h3 * coneMT yd2 f3
  hh3 : coneMT yd2 f3 * h3 = -1

namespace ConeRetract

variable {R : Type*} [CommRing R] {X0 X1 X2 X3 Y0 Y1 Y2 Y3 Q : Type*}
  [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Y0] [Fintype Y1] [Fintype Y2]
  [Fintype Y3] [Fintype Q] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
  {xd0 : Matrix X1 X0 R} {xd1 : Matrix X2 X1 R} {xd2 : Matrix X3 X2 R}
  {yd0 : Matrix Y1 Y0 R} {yd1 : Matrix Y2 Y1 R} {yd2 : Matrix Y3 Y2 R}

/-- **Transport along a ring hom.** -/
def map {S : Type*} [CommRing S] (φ : R →+* S) (D : ConeRetract R Q xd0 xd1 xd2 yd0 yd1 yd2) :
    ConeRetract S Q (xd0.map φ) (xd1.map φ) (xd2.map φ) (yd0.map φ) (yd1.map φ) (yd2.map φ) where
  f0 := D.f0.map φ
  f1 := D.f1.map φ
  f2 := D.f2.map φ
  f3 := D.f3.map φ
  hf0 := by rw [← Matrix.map_mul, ← Matrix.map_mul, D.hf0]
  hf1 := by rw [← Matrix.map_mul, ← Matrix.map_mul, D.hf1]
  hf2 := by rw [← Matrix.map_mul, ← Matrix.map_mul, D.hf2]
  qd := D.qd.map φ
  i1 := D.i1.map φ
  i2 := D.i2.map φ
  p1 := D.p1.map φ
  p2 := D.p2.map φ
  h0 := D.h0.map φ
  h1 := D.h1.map φ
  h2 := D.h2.map φ
  h3 := D.h3.map φ
  hi1 := by rw [← coneM_map, ← Matrix.map_mul, ← Matrix.map_mul, D.hi1]
  hi2 := by rw [← coneMT_map, ← Matrix.map_mul, D.hi2, Matrix.map_zero _ (map_zero φ)]
  hp1 := by rw [← coneM_map, ← Matrix.map_mul, ← Matrix.map_mul, D.hp1]
  hp0 := by rw [← coneM_map, ← Matrix.map_mul, D.hp0, Matrix.map_zero _ (map_zero φ)]
  hpi1 := by rw [← Matrix.map_mul, D.hpi1, Matrix.map_one _ (map_zero φ) (map_one φ)]
  hpi2 := by rw [← Matrix.map_mul, D.hpi2, Matrix.map_one _ (map_zero φ) (map_one φ)]
  hh0 := by
    rw [← coneM1_map, ← coneM_map, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_add _ (map_add φ), D.hh0, Matrix.map_neg _ (map_neg φ),
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  hh1 := by
    rw [← coneM_map, ← coneM_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_add _ (map_add φ), ← D.hh1, Matrix.map_sub _ (map_sub φ),
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  hh2 := by
    rw [← coneM_map, ← coneMT_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_add _ (map_add φ), ← D.hh2, Matrix.map_sub _ (map_sub φ),
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  hh3 := by
    rw [← coneMT_map, ← Matrix.map_mul, D.hh3, Matrix.map_neg _ (map_neg φ),
      Matrix.map_one _ (map_zero φ) (map_one φ)]

/-- Over a zero ring every choice works (used at stage `s = 0`, where `ZMod (2 ^ 0)` is zero). -/
def ofSubsingleton [Subsingleton R] : ConeRetract R Q xd0 xd1 xd2 yd0 yd1 yd2 where
  f0 := 0
  f1 := 0
  f2 := 0
  f3 := 0
  hf0 := Subsingleton.elim _ _
  hf1 := Subsingleton.elim _ _
  hf2 := Subsingleton.elim _ _
  qd := 0
  i1 := 0
  i2 := 0
  p1 := 0
  p2 := 0
  h0 := 0
  h1 := 0
  h2 := 0
  h3 := 0
  hi1 := Subsingleton.elim _ _
  hi2 := Subsingleton.elim _ _
  hp1 := Subsingleton.elim _ _
  hp0 := Subsingleton.elim _ _
  hpi1 := Subsingleton.elim _ _
  hpi2 := Subsingleton.elim _ _
  hh0 := Subsingleton.elim _ _
  hh1 := Subsingleton.elim _ _
  hh2 := Subsingleton.elim _ _
  hh3 := Subsingleton.elim _ _

end ConeRetract

section Stack

/-- Stack a family of stage matrices into one matrix over the product ring. -/
def stk {Rs : ℕ → Type*} {m n : Type*} (A : ∀ s, Matrix m n (Rs s)) : Matrix m n (∀ s, Rs s) :=
  fun i j s => A s i j

variable {Rs : ℕ → Type*} [∀ s, CommRing (Rs s)]

theorem stk_map_eval {m n : Type*} (A : ∀ s, Matrix m n (Rs s)) (s : ℕ) :
    (stk A).map (Pi.evalRingHom Rs s) = A s := rfl

theorem eq_of_map_eval {m n : Type*} {M N : Matrix m n (∀ s, Rs s)}
    (h : ∀ s, M.map (Pi.evalRingHom Rs s) = N.map (Pi.evalRingHom Rs s)) : M = N := by
  funext i j
  funext s
  exact congrFun (congrFun (h s) i) j

end Stack

namespace ConeRetract

variable {X0 X1 X2 X3 Y0 Y1 Y2 Y3 Q : Type*}
  [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Y0] [Fintype Y1] [Fintype Y2]
  [Fintype Y3] [Fintype Q] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]
  {Rs : ℕ → Type*} [∀ s, CommRing (Rs s)]
  {xd0 : ∀ s, Matrix X1 X0 (Rs s)} {xd1 : ∀ s, Matrix X2 X1 (Rs s)}
  {xd2 : ∀ s, Matrix X3 X2 (Rs s)} {yd0 : ∀ s, Matrix Y1 Y0 (Rs s)}
  {yd1 : ∀ s, Matrix Y2 Y1 (Rs s)} {yd2 : ∀ s, Matrix Y3 Y2 (Rs s)}

/-- **A family of stage packages is a package over the product ring.** -/
def stack (D : ∀ s, ConeRetract (Rs s) Q (xd0 s) (xd1 s) (xd2 s) (yd0 s) (yd1 s) (yd2 s)) :
    ConeRetract (∀ s, Rs s) Q (stk xd0) (stk xd1) (stk xd2) (stk yd0) (stk yd1) (stk yd2) where
  f0 := stk fun s => (D s).f0
  f1 := stk fun s => (D s).f1
  f2 := stk fun s => (D s).f2
  f3 := stk fun s => (D s).f3
  hf0 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, Matrix.map_mul, stk_map_eval, stk_map_eval, stk_map_eval, stk_map_eval]
    exact (D s).hf0
  hf1 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, Matrix.map_mul, stk_map_eval, stk_map_eval, stk_map_eval, stk_map_eval]
    exact (D s).hf1
  hf2 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, Matrix.map_mul, stk_map_eval, stk_map_eval, stk_map_eval, stk_map_eval]
    exact (D s).hf2
  qd := stk fun s => (D s).qd
  i1 := stk fun s => (D s).i1
  i2 := stk fun s => (D s).i2
  p1 := stk fun s => (D s).p1
  p2 := stk fun s => (D s).p2
  h0 := stk fun s => (D s).h0
  h1 := stk fun s => (D s).h1
  h2 := stk fun s => (D s).h2
  h3 := stk fun s => (D s).h3
  hi1 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, Matrix.map_mul, coneM_map]
    exact (D s).hi1
  hi2 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, coneMT_map, Matrix.map_zero _ (map_zero _)]
    exact (D s).hi2
  hp1 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, Matrix.map_mul, coneM_map]
    exact (D s).hp1
  hp0 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, coneM_map, Matrix.map_zero _ (map_zero _)]
    exact (D s).hp0
  hpi1 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (D s).hpi1
  hpi2 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (D s).hpi2
  hh0 := eq_of_map_eval fun s => by
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, coneM1_map, coneM_map,
      Matrix.map_neg _ (map_neg _), Matrix.map_one _ (map_zero _) (map_one _)]
    exact (D s).hh0
  hh1 := eq_of_map_eval fun s => by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul,
      Matrix.map_mul, coneM_map, coneM_map, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (D s).hh1
  hh2 := eq_of_map_eval fun s => by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul,
      Matrix.map_mul, coneM_map, coneMT_map, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (D s).hh2
  hh3 := eq_of_map_eval fun s => by
    rw [Matrix.map_mul, coneMT_map, Matrix.map_neg _ (map_neg _),
      Matrix.map_one _ (map_zero _) (map_one _)]
    exact (D s).hh3

end ConeRetract

section ULim

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
  {X0 X1 X2 X3 Y0 Y1 Y2 Y3 Q : Type*}
  [Fintype X0] [Fintype X1] [Fintype X2] [Fintype X3] [Fintype Y0] [Fintype Y1] [Fintype Y2]
  [Fintype Y3] [Fintype Q] [DecidableEq X0] [DecidableEq X1] [DecidableEq X2] [DecidableEq X3]
  [DecidableEq Y0] [DecidableEq Y1] [DecidableEq Y2] [DecidableEq Y3] [DecidableEq Q]

theorem mlim_eq_stk_map {m n : Type*} (A : ∀ s, Matrix m n (ZMod (2 ^ s))) :
    mlim U hU A = (stk A).map (ulimZ U hU) := rfl

/-- **The `U`-limit of the stage packages** is a package over `ℤ_[2]` on the limit matrices. -/
def ConeRetract.ulim {xd0 : ∀ s, Matrix X1 X0 (ZMod (2 ^ s))} {xd1 : ∀ s, Matrix X2 X1 (ZMod (2 ^ s))}
    {xd2 : ∀ s, Matrix X3 X2 (ZMod (2 ^ s))} {yd0 : ∀ s, Matrix Y1 Y0 (ZMod (2 ^ s))}
    {yd1 : ∀ s, Matrix Y2 Y1 (ZMod (2 ^ s))} {yd2 : ∀ s, Matrix Y3 Y2 (ZMod (2 ^ s))}
    (D : ∀ s, ConeRetract (ZMod (2 ^ s)) Q (xd0 s) (xd1 s) (xd2 s) (yd0 s) (yd1 s) (yd2 s)) :
    ConeRetract ℤ_[2] Q (mlim U hU xd0) (mlim U hU xd1) (mlim U hU xd2) (mlim U hU yd0)
      (mlim U hU yd1) (mlim U hU yd2) :=
  (ConeRetract.stack D).map (ulimZ U hU)

theorem ConeRetract.ulim_qd {xd0 : ∀ s, Matrix X1 X0 (ZMod (2 ^ s))}
    {xd1 : ∀ s, Matrix X2 X1 (ZMod (2 ^ s))} {xd2 : ∀ s, Matrix X3 X2 (ZMod (2 ^ s))}
    {yd0 : ∀ s, Matrix Y1 Y0 (ZMod (2 ^ s))} {yd1 : ∀ s, Matrix Y2 Y1 (ZMod (2 ^ s))}
    {yd2 : ∀ s, Matrix Y3 Y2 (ZMod (2 ^ s))}
    (D : ∀ s, ConeRetract (ZMod (2 ^ s)) Q (xd0 s) (xd1 s) (xd2 s) (yd0 s) (yd1 s) (yd2 s)) :
    (ConeRetract.ulim U hU D).qd = mlim U hU (fun s => (D s).qd) := rfl

end ULim

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
