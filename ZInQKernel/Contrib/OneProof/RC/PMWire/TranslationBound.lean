import ZInQKernel.Contrib.OneProof.RC.PMWire.Cusps
import ZInQKernel.Contrib.OneProof.RC.Stages.UniformBound

/-! The uniform two-prime multiplier kills the rational Atkin–Lehner translations
in the good integral rows (tex 8295–8297). -/

noncomputable section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory WeierstrassCurve
open scoped MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace ZInQ.Manuscript.RC.PMWire.GoodRow

open PreparedParam Stages

variable {R : Type} [CommRing R] [Algebra R ℚ]
  {ell N : ℕ} [Fact ell.Prime] [NeZero N] {K : Type} [Field K] [Algebra (ZMod ell) K] [DecidableEq K]
  {Ebar : WeierstrassCurve (ZMod ell)} {X : PMAdelic.CoarseFibre}
  {E₀ : WeierstrassCurve ℚ} [E₀.IsElliptic] {π : rationalSource N ⟶ ellipticTarget E₀}
  (G : GoodRow R ell N K Ebar X π)

private def complexSection :
    ((𝟙_ (Over (Spec (.of ℚ)))) ⟶ G.genericE) →*
      Multiplicative (E₀.baseChange ℂ).toAffine.Point :=
  G.readComplex.comp
    { toFun := fun t => toUnit complexBase ≫ t
      map_one' := MonObj.comp_one _
      map_mul' := fun t u => MonObj.comp_mul _ t u }

private theorem map_projectiveValue_section
    (t : (𝟙_ (Over (Spec (.of ℚ)))) ⟶ G.genericE) :
    Affine.Point.map (W' := E₀.toAffine) (Algebra.ofId ℚ ℂ)
        (projectiveValue (t.left ≫ G.jE.hom.left)) = (G.complexSection t).toAdd := by
  let k : complexBase ⟶ 𝟙_ (Over (Spec (.of ℚ))) := toUnit _
  have hk : k.left = Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ)) := Over.w k
  calc
    _ = projectiveValue (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ)) ≫
          (t.left ≫ G.jE.hom.left)) :=
      projectiveValue_map (E := E₀) (Algebra.ofId ℚ ℂ) (t.left ≫ G.jE.hom.left)
    _ = (G.complexSection t).toAdd := by
      change _ = (G.readComplex (k ≫ t)).toAdd
      rw [G.readComplex_eq]
      change _ = projectiveValue ((k.left ≫ t.left) ≫ G.jE.hom.left)
      rw [hk, Category.assoc]

/-- Read the rational section on the integral row's actual generic elliptic model.
The group law descends from its complex point reading. -/
def rationalValue : Additive ((𝟙_ (Over (Spec (.of ℚ)))) ⟶ G.genericE) →+
    (E₀.baseChange ℚ).toAffine.Point where
  toFun t := projectiveValue (t.toMul.left ≫ G.jE.hom.left)
  map_zero' := by
    let j := Affine.Point.map (W' := E₀.toAffine) (Algebra.ofId ℚ ℂ)
    let o : (𝟙_ (Over (Spec (.of ℚ)))) ⟶ G.genericE := 1
    apply (show Function.Injective j from Affine.Point.map_injective _)
    change j (projectiveValue (o.left ≫ G.jE.hom.left)) = j 0
    calc
      _ = (G.complexSection o).toAdd := G.map_projectiveValue_section o
      _ = j 0 := by rw [show G.complexSection o = 1 from map_one _, map_zero]
  map_add' t u := by
    let j := Affine.Point.map (W' := E₀.toAffine) (Algebra.ofId ℚ ℂ)
    apply (show Function.Injective j from Affine.Point.map_injective _)
    change j (projectiveValue ((t.toMul * u.toMul).left ≫ G.jE.hom.left)) =
      j (projectiveValue (t.toMul.left ≫ G.jE.hom.left) +
        projectiveValue (u.toMul.left ≫ G.jE.hom.left))
    calc
      _ = (G.complexSection (t.toMul * u.toMul)).toAdd :=
        G.map_projectiveValue_section (t.toMul * u.toMul)
      _ = (G.complexSection t.toMul).toAdd + (G.complexSection u.toMul).toAdd := by
        rw [map_mul]
      _ = _ := (congrArg₂ (· + ·) (G.map_projectiveValue_section t.toMul)
        (G.map_projectiveValue_section u.toMul)).symm.trans (map_add j _ _).symm

theorem rationalValue_injective : Function.Injective G.rationalValue := by
  intro t u h
  let o := (1 : (𝟙_ (Over (Spec (.of ℚ)))) ⟶ G.genericE).left ≫ G.jE.hom.left
  have ho : projectiveValue o = 0 := map_zero G.rationalValue
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact (cancel_mono G.jE.hom.left).mp
    (AtkinRational.projectiveValue_injective_of_origin E₀ o ho h)

/-- The same two good primes used for the native torsion bound also supply the multiplier
condition for every Atkin–Lehner translation in a row of this integral equation. -/
theorem killsTranslation_twoPrime (C : WeierstrassCurve ℤ) (hC : C.baseChange ℚ = E₀)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : ¬ (p : ℤ) ∣ C.Δ) (hq : ¬ (q : ℤ) ∣ C.Δ) (L₀ : ℕ) :
    G.KillsTranslation (L₀ * (4 * (reductionBound (finiteCount C p) *
      reductionBound (finiteCount C q)))) := by
  subst E₀
  have hmodel : (C.baseChange ℚ).baseChange ℚ = C.map (Int.castRingHom ℚ) := by
    change (C.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℚ) = _
    rw [WeierstrassCurve.map_map]
    congr 1
  have bound : ∀ P : ((C.baseChange ℚ).baseChange ℚ).toAffine.Point,
      IsOfFinAddOrder P →
      (reductionBound (finiteCount C p) * reductionBound (finiteCount C q)) • P = 0 := by
    rw [hmodel]
    exact fun _ ht => uniform_two_prime_bound C hpq hp hq (by simp) ht
  intro v _ _ ht
  let t := Additive.ofMul (G.translationQ v)
  obtain ⟨n, hn, he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  have htor : IsOfFinAddOrder (G.rationalValue t) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n, hn, by rw [← map_nsmul, show n • t = 0 from he, map_zero]⟩
  apply G.rationalValue_injective
  change G.rationalValue ((L₀ * (4 * (reductionBound (finiteCount C p) *
    reductionBound (finiteCount C q)))) • t) = G.rationalValue 0
  rw [map_nsmul, map_zero, mul_nsmul', mul_nsmul', bound _ htor, nsmul_zero, nsmul_zero]

end ZInQ.Manuscript.RC.PMWire.GoodRow
