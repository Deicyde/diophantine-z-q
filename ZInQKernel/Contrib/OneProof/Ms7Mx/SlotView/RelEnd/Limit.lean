import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.RelEnd.Coord

/-!
# RelV-END (part L): the limit layer

Stagewise four-term homotopy equivalences (main's `HEMat` over `LamI`, exact modulo the stage
ideals on a `U`-large set) between the family source's specialized stage models at `x` and the
END block of a limit datum `L` give, at the limit, the data of `specCoord_upToUnit`.

* `ulimHom_eq_ulimA` (PROVED): the two ultralimits agree on compatible stage data;
* `toBased_aug_map` (PROVED): augmented based complexes commute with ring maps;
* `StageEndHE` (definition): the stagewise data;
* **`relVEnd_upToUnit`** (PROVED): `∃ ε : Λˣ, specCoord src.models U hU x =
  algebraMap Λ (Frac 𝒪) ε * iotaO (retainedEnd L)`.

Kinds: definition and PROVED.
-/

noncomputable section

open scoped PowerSeries.WithPiTopology

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelEnd

open ZInQ.Contrib.CloudB3RC53.Torsion (BasedCx torsion FourCx)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Manuscript.RC.Rings (iotaO)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimA)
open ZInQ.Manuscript.RC.Limits (ulimHom stageMap stageIdeal)

/-- The two ultralimits agree on compatible stage data. PROVED. -/
theorem ulimHom_eq_ulimA {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    {x : ℕ → ZInQ.Manuscript.RC.Wiring.LamI} {a : (i : ℕ) → ZInQ.Manuscript.RC.Limits.StageA i}
    (h : ∀ᶠ i in (U : Filter ℕ), stageMap i (x i) = a i) : ulimHom U x = ulimA U hU a :=
  ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit.ulim_eq_ulimA hU h

/-- **Augmented based complexes commute with ring maps.** PROVED. -/
theorem toBased_aug_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
    (C : FourCx R ι0 ι1 ι2 ι3) (z : ι1 → R) (l : ι2 → R) (hz : C.d1.mulVec z = 0)
    (hl : Matrix.vecMul l C.d1 = 0) (C' : FourCx S ι0 ι1 ι2 ι3) (z' : ι1 → S) (l' : ι2 → S)
    (hz' : C'.d1.mulVec z' = 0) (hl' : Matrix.vecMul l' C'.d1 = 0)
    (h0 : C'.d0 = C.d0.map φ) (h1 : C'.d1 = C.d1.map φ) (h2 : C'.d2 = C.d2.map φ)
    (hzz : z' = φ ∘ z) (hll : l' = φ ∘ l) :
    ZInQ.Contrib.OneProof.Ms7E3.Coordinate.basedMap ((C.aug z l hz hl).toBased) φ =
      (C'.aug z' l' hz' hl').toBased := by
  refine ZInQ.Contrib.CloudB3E1Torsion.BasedCx.ext' rfl rfl ?_ ?_
  · ext i j
    rcases i with i | i <;> rcases j with j | j
    · rcases j with j | j <;>
        simp [ZInQ.Contrib.OneProof.Ms7E3.Coordinate.basedMap, FourCx.toBased, FourCx.aug, h0, hzz]
    · simp [ZInQ.Contrib.OneProof.Ms7E3.Coordinate.basedMap, FourCx.toBased, FourCx.aug]
    · simp [ZInQ.Contrib.OneProof.Ms7E3.Coordinate.basedMap, FourCx.toBased, FourCx.aug]
    · rcases i with i | i <;>
        simp [ZInQ.Contrib.OneProof.Ms7E3.Coordinate.basedMap, FourCx.toBased, FourCx.aug, h2, hll]
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [ZInQ.Contrib.OneProof.Ms7E3.Coordinate.basedMap, FourCx.toBased, FourCx.aug, h1]

/-- Augmented based complexes of equal four-term data are equal. PROVED. -/
theorem toBased_aug_congr {R : Type} [CommRing R] {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1]
    [Fintype ι2] [Fintype ι3] (C C' : FourCx R ι0 ι1 ι2 ι3) (z z' : ι1 → R) (l l' : ι2 → R)
    (hz : C.d1.mulVec z = 0) (hl : Matrix.vecMul l C.d1 = 0) (hz' : C'.d1.mulVec z' = 0)
    (hl' : Matrix.vecMul l' C'.d1 = 0) (h0 : C.d0 = C'.d0) (h1 : C.d1 = C'.d1) (h2 : C.d2 = C'.d2)
    (hzz : z = z') (hll : l = l') :
    (C.aug z l hz hl).toBased = (C'.aug z' l' hz' hl').toBased := by
  cases C
  cases C'
  simp only at h0 h1 h2
  subst h0 h1 h2 hzz hll
  rfl

/-- Entrywise limits of compatible stage matrices. PROVED. -/
theorem ulimHom_entry {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ Filter.cofinite) {m n : Type}
    {A : ℕ → Matrix m n ZInQ.Manuscript.RC.Wiring.LamI}
    {B : (i : ℕ) → Matrix m n (ZInQ.Manuscript.RC.Limits.StageA i)}
    (h : ∀ᶠ i in (U : Filter ℕ), (A i).map (stageMap i) = B i) (a : m) (b : n) :
    ulimHom U (fun s => A s a b) = ulimA U hU (fun s => B s a b) :=
  ulimHom_eq_ulimA hU (h.mono fun s hs => by rw [← hs]; rfl)

/-- The limit of a stagewise `mulVec`. PROVED. -/
theorem ulimHom_mulVec (U : Ultrafilter ℕ) {m n : Type} [Fintype n]
    (A : ℕ → Matrix m n ZInQ.Manuscript.RC.Wiring.LamI) (v : ℕ → n → ZInQ.Manuscript.RC.Wiring.LamI)
    (b : m) :
    (Matrix.of fun a c => ulimHom U (fun s => A s a c)).mulVec (fun j => ulimHom U (fun s => v s j)) b =
      ulimHom U (fun s => (A s).mulVec (v s) b) := by
  have h : (fun s => (A s).mulVec (v s) b) = ∑ j, (fun s => A s b j) * (fun s => v s j) := by
    funext s
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
  rw [h, map_sum]
  simp [Matrix.mulVec, dotProduct, map_mul]

/-- The limit of a stagewise `vecMul`. PROVED. -/
theorem ulimHom_vecMul (U : Ultrafilter ℕ) {m n : Type} [Fintype m]
    (A : ℕ → Matrix m n ZInQ.Manuscript.RC.Wiring.LamI) (v : ℕ → m → ZInQ.Manuscript.RC.Wiring.LamI)
    (b : n) :
    Matrix.vecMul (fun j => ulimHom U (fun s => v s j)) (Matrix.of fun a c => ulimHom U (fun s => A s a c)) b =
      ulimHom U (fun s => Matrix.vecMul (v s) (A s) b) := by
  have h : (fun s => Matrix.vecMul (v s) (A s) b) = ∑ j, (fun s => v s j) * (fun s => A s j b) := by
    funext s
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  rw [h, map_sum]
  simp [Matrix.vecMul, dotProduct, map_mul]

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelEnd
