import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.CentralFibre.Cohomology

/-!
# Central fibre lane, D-b: the cone sequence of a map of four-term complexes

Generic module algebra over a commutative ring `R`. `X : X0 → X1 → X2 → X3` and
`Y : Y0 → Y1 → Y2 → Y3` are four-term complexes (differentials `a0 a1 a2`, `b0 b1 b2`) and
`f0 … f3` a chain map (only the commuting squares are used). The cone has
`C^k = X^{k+1} × Y^k` with `d (x, y) = (-a x, f x + b y)`; its differentials out of degrees
`-1, 0, 1, 2` are `cm1 c0 c1 c2`. `HK p q` is the homology at the middle of `p, q` (the
expression of `Ms7Mx.E3.HomAt`).

* `hkMap`: homology is functorial for commuting ladders.
* `fH1_bijective`: if `H⁰(C) = H¹(C) = 0` then `H¹(X) → H¹(Y)` is bijective.
* `cone_five`: if `H¹(C) = H³(C) = 0` then
  `0 → H²(X) → H²(Y) → H²(C) → H³(X) → H³(Y) → 0` is exact.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre

open Module Submodule

section HKMap

variable {R : Type*} [CommRing R] {M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₁] [Module R N₁]
  [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₃] [Module R N₃]

theorem ker_map_of_square {g : M₂ →ₗ[R] M₃} {g' : N₂ →ₗ[R] N₃} (β : M₂ →ₗ[R] N₂)
    (γ : M₃ →ₗ[R] N₃) (hg : g' ∘ₗ β = γ ∘ₗ g) (x : M₂) (hx : x ∈ LinearMap.ker g) :
    β x ∈ LinearMap.ker g' := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← LinearMap.comp_apply, hg, LinearMap.comp_apply, hx, map_zero]

/-- Homology is functorial for commuting ladders. -/
def hkMap {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} {f' : N₁ →ₗ[R] N₂} {g' : N₂ →ₗ[R] N₃}
    (α : M₁ →ₗ[R] N₁) (β : M₂ →ₗ[R] N₂) (γ : M₃ →ₗ[R] N₃) (hf : f' ∘ₗ α = β ∘ₗ f)
    (hg : g' ∘ₗ β = γ ∘ₗ g) : HK f g →ₗ[R] HK f' g' :=
  Submodule.mapQ _ _
    (β.restrict (p := LinearMap.ker g) (q := LinearMap.ker g') (ker_map_of_square β γ hg))
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      refine ⟨α y, ?_⟩
      show f' (α y) = β x
      rw [← LinearMap.comp_apply, hf, LinearMap.comp_apply]
      exact congrArg β hy)

theorem hkMap_mk {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} {f' : N₁ →ₗ[R] N₂} {g' : N₂ →ₗ[R] N₃}
    (α : M₁ →ₗ[R] N₁) (β : M₂ →ₗ[R] N₂) (γ : M₃ →ₗ[R] N₃) (hf : f' ∘ₗ α = β ∘ₗ f)
    (hg : g' ∘ₗ β = γ ∘ₗ g) (x : M₂) (hx : x ∈ LinearMap.ker g) :
    hkMap α β γ hf hg (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨β x, ker_map_of_square β γ hg x hx⟩ := rfl

theorem hk_mk_eq_zero {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (x : M₂) (hx : x ∈ LinearMap.ker g) :
    (Submodule.Quotient.mk ⟨x, hx⟩ : HK f g) = 0 ↔ x ∈ LinearMap.range f :=
  Submodule.Quotient.mk_eq_zero _

theorem hk_mk_eq_mk {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (x y : M₂) (hx : x ∈ LinearMap.ker g)
    (hy : y ∈ LinearMap.ker g) :
    (Submodule.Quotient.mk ⟨x, hx⟩ : HK f g) = Submodule.Quotient.mk ⟨y, hy⟩ ↔
      x - y ∈ LinearMap.range f :=
  Submodule.Quotient.eq _

theorem hk_induction {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (z : HK f g) :
    ∃ (x : M₂) (hx : x ∈ LinearMap.ker g), z = Submodule.Quotient.mk ⟨x, hx⟩ := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  exact ⟨x, hx, rfl⟩

end HKMap

section Cone

variable {R : Type*} [CommRing R]
  {X0 X1 X2 X3 Y0 Y1 Y2 Y3 : Type*}
  [AddCommGroup X0] [Module R X0] [AddCommGroup X1] [Module R X1] [AddCommGroup X2] [Module R X2]
  [AddCommGroup X3] [Module R X3] [AddCommGroup Y0] [Module R Y0] [AddCommGroup Y1] [Module R Y1]
  [AddCommGroup Y2] [Module R Y2] [AddCommGroup Y3] [Module R Y3]
  {ZX ZY : Type*} [AddCommGroup ZX] [Module R ZX] [AddCommGroup ZY] [Module R ZY]

/-- Cone differential out of degree `-1`: `X0 → X1 × Y0`. -/
def cm1 (a0 : X0 →ₗ[R] X1) (f0 : X0 →ₗ[R] Y0) : X0 →ₗ[R] X1 × Y0 := LinearMap.prod (-a0) f0

/-- Cone differential out of degree `k` for `k = 0, 1`: `X^{k+1} × Y^k → X^{k+2} × Y^{k+1}`. -/
def cmid {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {A' B' : Type*} [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
    (a : A →ₗ[R] A') (b : B →ₗ[R] B') (f : A →ₗ[R] B') : A × B →ₗ[R] A' × B' :=
  LinearMap.prod (-(a ∘ₗ LinearMap.fst _ _ _)) (f ∘ₗ LinearMap.fst _ _ _ + b ∘ₗ LinearMap.snd _ _ _)

/-- Cone differential out of degree `2`: `X3 × Y2 → Y3`. -/
def ctop (b2 : Y2 →ₗ[R] Y3) (f3 : X3 →ₗ[R] Y3) : X3 × Y2 →ₗ[R] Y3 :=
  f3 ∘ₗ LinearMap.fst _ _ _ + b2 ∘ₗ LinearMap.snd _ _ _

omit [AddCommGroup Y0] [Module R Y0] in
theorem cm1_apply (a0 : X0 →ₗ[R] X1) (f0 : X0 →ₗ[R] Y1) (x : X0) :
    cm1 a0 f0 x = (-a0 x, f0 x) := rfl

theorem cmid_apply {A B A' B' : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
    (a : A →ₗ[R] A') (b : B →ₗ[R] B') (f : A →ₗ[R] B') (x : A) (y : B) :
    cmid a b f (x, y) = (-a x, f x + b y) := rfl

theorem ctop_apply (b2 : Y2 →ₗ[R] Y3) (f3 : X3 →ₗ[R] Y3) (x : X3) (y : Y2) :
    ctop b2 f3 (x, y) = f3 x + b2 y := rfl

variable {a0 : X0 →ₗ[R] X1} {a1 : X1 →ₗ[R] X2} {a2 : X2 →ₗ[R] X3}
  {b0 : Y0 →ₗ[R] Y1} {b1 : Y1 →ₗ[R] Y2} {b2 : Y2 →ₗ[R] Y3}
  {f0 : X0 →ₗ[R] Y0} {f1 : X1 →ₗ[R] Y1} {f2 : X2 →ₗ[R] Y2} {f3 : X3 →ₗ[R] Y3}

/-- `H¹(X) → H¹(Y)`. -/
def fH1 (h1 : b0 ∘ₗ f0 = f1 ∘ₗ a0) (h2 : b1 ∘ₗ f1 = f2 ∘ₗ a1) : HK a0 a1 →ₗ[R] HK b0 b1 :=
  hkMap f0 f1 f2 h1 h2

/-- `H²(X) → H²(Y)`. -/
def fH2 (h2 : b1 ∘ₗ f1 = f2 ∘ₗ a1) (h3 : b2 ∘ₗ f2 = f3 ∘ₗ a2) : HK a1 a2 →ₗ[R] HK b1 b2 :=
  hkMap f1 f2 f3 h2 h3

/-- `H³(X) → H³(Y)` (the last term of a four-term complex). -/
def fH3 (h3 : b2 ∘ₗ f2 = f3 ∘ₗ a2) :
    HK a2 (0 : X3 →ₗ[R] ZX) →ₗ[R] HK b2 (0 : Y3 →ₗ[R] ZY) :=
  hkMap f2 f3 0 h3 (LinearMap.ext fun _ => rfl)

theorem sq_inr_mid : cmid a2 b1 f2 ∘ₗ LinearMap.inr R X2 Y1 = LinearMap.inr R X3 Y2 ∘ₗ b1 :=
  LinearMap.ext fun y => by simp [cmid]

theorem sq_inr_top : ctop b2 f3 ∘ₗ LinearMap.inr R X3 Y2 = LinearMap.id ∘ₗ b2 :=
  LinearMap.ext fun y => by simp [ctop]

theorem sq_fst_mid : a2 ∘ₗ (-LinearMap.fst R X2 Y1) = LinearMap.fst R X3 Y2 ∘ₗ cmid a2 b1 f2 :=
  LinearMap.ext fun p => by simp [cmid]

theorem sq_fst_top : (0 : X3 →ₗ[R] ZX) ∘ₗ LinearMap.fst R X3 Y2 =
    (0 : Y3 →ₗ[R] ZX) ∘ₗ ctop b2 f3 :=
  LinearMap.ext fun _ => rfl

/-- `H²(Y) → H²(C)`, `y ↦ (0, y)`. -/
def iH2 : HK b1 b2 →ₗ[R] HK (cmid a2 b1 f2) (ctop b2 f3) :=
  hkMap (LinearMap.inr R X2 Y1) (LinearMap.inr R X3 Y2) LinearMap.id sq_inr_mid sq_inr_top

/-- `H²(C) → H³(X)`, `(x, y) ↦ x`. -/
def pH2 : HK (cmid a2 b1 f2) (ctop b2 f3) →ₗ[R] HK a2 (0 : X3 →ₗ[R] ZX) :=
  hkMap (-LinearMap.fst R X2 Y1) (LinearMap.fst R X3 Y2) 0 sq_fst_mid sq_fst_top

/-- **`H¹(X) ≅ H¹(Y)`** when the cone has no `H⁰` and no `H¹`. -/
theorem fH1_bijective (h1 : b0 ∘ₗ f0 = f1 ∘ₗ a0) (h2 : b1 ∘ₗ f1 = f2 ∘ₗ a1)
    (hC0 : Subsingleton (HK (cm1 a0 f0) (cmid a1 b0 f1)))
    (hC1 : Subsingleton (HK (cmid a1 b0 f1) (cmid a2 b1 f2))) :
    Function.Bijective (fH1 h1 h2) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hk_induction z
    rw [fH1, hkMap_mk, hk_mk_eq_zero] at hz
    obtain ⟨y, hy⟩ := hz
    have hc : ((x, -y) : X1 × Y0) ∈ LinearMap.ker (cmid a1 b0 f1) := by
      rw [LinearMap.mem_ker, cmid_apply, LinearMap.mem_ker.mp hx, neg_zero, map_neg, hy, add_neg_cancel]
      rfl
    have h0 := Subsingleton.elim
      (Submodule.Quotient.mk ⟨_, hc⟩ : HK (cm1 a0 f0) (cmid a1 b0 f1)) 0
    rw [hk_mk_eq_zero] at h0
    obtain ⟨w, hw⟩ := h0
    rw [cm1_apply, Prod.mk.injEq] at hw
    rw [hk_mk_eq_zero]
    exact ⟨-w, by rw [map_neg, hw.1]⟩
  · intro z
    obtain ⟨y, hy, rfl⟩ := hk_induction z
    have hc : ((0, y) : X2 × Y1) ∈ LinearMap.ker (cmid a2 b1 f2) := by
      rw [LinearMap.mem_ker, cmid_apply, map_zero, neg_zero, map_zero, zero_add,
        LinearMap.mem_ker.mp hy]
      rfl
    have h0 := Subsingleton.elim
      (Submodule.Quotient.mk ⟨_, hc⟩ : HK (cmid a1 b0 f1) (cmid a2 b1 f2)) 0
    rw [hk_mk_eq_zero] at h0
    obtain ⟨⟨x', y'⟩, hw⟩ := h0
    rw [cmid_apply, Prod.mk.injEq] at hw
    have hx' : x' ∈ LinearMap.ker a1 := by
      rw [LinearMap.mem_ker]; exact neg_eq_zero.mp hw.1
    refine ⟨Submodule.Quotient.mk ⟨x', hx'⟩, ?_⟩
    rw [fH1, hkMap_mk, hk_mk_eq_mk]
    exact ⟨-y', by rw [map_neg, ← hw.2]; abel⟩

/-- **The cone five-term sequence**: if the cone has no `H¹` and no `H³`, then
`0 → H²(X) → H²(Y) → H²(C) → H³(X) → H³(Y) → 0` is exact. -/
theorem cone_five (h2 : b1 ∘ₗ f1 = f2 ∘ₗ a1) (h3 : b2 ∘ₗ f2 = f3 ∘ₗ a2)
    (hC1 : Subsingleton (HK (cmid a1 b0 f1) (cmid a2 b1 f2)))
    (hC3 : Subsingleton (HK (ctop b2 f3) (0 : Y3 →ₗ[R] ZY))) :
    Function.Injective (fH2 h2 h3) ∧
      Function.Exact (fH2 h2 h3) (iH2 (a2 := a2) (b1 := b1) (b2 := b2) (f2 := f2) (f3 := f3)) ∧
      Function.Exact (iH2 (a2 := a2) (b1 := b1) (b2 := b2) (f2 := f2) (f3 := f3))
        (pH2 (a2 := a2) (b1 := b1) (b2 := b2) (f2 := f2) (f3 := f3) (ZX := ZX)) ∧
      Function.Exact (pH2 (a2 := a2) (b1 := b1) (b2 := b2) (f2 := f2) (f3 := f3) (ZX := ZX))
        (fH3 (ZX := ZX) (ZY := ZY) h3) ∧
      Function.Surjective (fH3 (ZX := ZX) (ZY := ZY) h3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- injectivity
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hk_induction z
    rw [fH2, hkMap_mk, hk_mk_eq_zero] at hz
    obtain ⟨y, hy⟩ := hz
    have hc : ((x, -y) : X2 × Y1) ∈ LinearMap.ker (cmid a2 b1 f2) := by
      rw [LinearMap.mem_ker, cmid_apply, LinearMap.mem_ker.mp hx, neg_zero, map_neg, hy,
        add_neg_cancel]
      rfl
    have h0 := Subsingleton.elim
      (Submodule.Quotient.mk ⟨_, hc⟩ : HK (cmid a1 b0 f1) (cmid a2 b1 f2)) 0
    rw [hk_mk_eq_zero] at h0
    obtain ⟨⟨w, w'⟩, hw⟩ := h0
    rw [cmid_apply, Prod.mk.injEq] at hw
    rw [hk_mk_eq_zero]
    exact ⟨-w, by rw [map_neg, hw.1]⟩
  · -- exactness at `H²(Y)`
    intro z
    obtain ⟨y, hy, rfl⟩ := hk_induction z
    constructor
    · intro hz
      rw [iH2, hkMap_mk, hk_mk_eq_zero] at hz
      obtain ⟨⟨x, y'⟩, hxy⟩ := hz
      rw [cmid_apply, Prod.mk.injEq] at hxy
      have hx : x ∈ LinearMap.ker a2 := by
        rw [LinearMap.mem_ker]
        have := hxy.1
        simp only [LinearMap.inr_apply] at this
        exact neg_eq_zero.mp this
      refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
      rw [fH2, hkMap_mk, hk_mk_eq_mk]
      refine ⟨-y', ?_⟩
      have := hxy.2
      simp only [LinearMap.inr_apply] at this
      rw [map_neg, ← this]
      abel
    · rintro ⟨w, hw⟩
      rw [← hw]
      obtain ⟨x, hx, rfl⟩ := hk_induction w
      rw [fH2, hkMap_mk, iH2, hkMap_mk, hk_mk_eq_zero]
      refine ⟨(x, 0), ?_⟩
      rw [cmid_apply, LinearMap.mem_ker.mp hx, neg_zero, map_zero, add_zero]
      rfl
  · -- exactness at `H²(C)`
    intro z
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hk_induction z
    constructor
    · intro hz
      rw [pH2, hkMap_mk, hk_mk_eq_zero] at hz
      obtain ⟨x', hx'⟩ := hz
      have hcyc : f3 x + b2 y = 0 := by
        have := LinearMap.mem_ker.mp hxy
        rwa [ctop_apply] at this
      have hy' : y + f2 x' ∈ LinearMap.ker b2 := by
        rw [LinearMap.mem_ker, map_add, ← LinearMap.comp_apply b2 f2, h3, LinearMap.comp_apply,
          hx']
        show b2 y + f3 x = 0
        rw [add_comm]
        exact hcyc
      refine ⟨Submodule.Quotient.mk ⟨_, hy'⟩, ?_⟩
      rw [iH2, hkMap_mk, hk_mk_eq_mk]
      refine ⟨(x', 0), ?_⟩
      have hx'' : a2 x' = x := hx'
      rw [cmid_apply, map_zero, add_zero, hx'']
      ext
      · simp
      · simp
    · rintro ⟨w, hw⟩
      rw [← hw]
      obtain ⟨y, hy, rfl⟩ := hk_induction w
      rw [iH2, hkMap_mk, pH2, hkMap_mk, hk_mk_eq_zero]
      exact ⟨0, by simp⟩
  · -- exactness at `H³(X)`
    intro z
    obtain ⟨x, hx, rfl⟩ := hk_induction z
    constructor
    · intro hz
      rw [fH3, hkMap_mk, hk_mk_eq_zero] at hz
      obtain ⟨y, hy⟩ := hz
      have hc : ((x, -y) : X3 × Y2) ∈ LinearMap.ker (ctop b2 f3) := by
        rw [LinearMap.mem_ker, ctop_apply, map_neg, hy, add_neg_cancel]
      refine ⟨Submodule.Quotient.mk ⟨_, hc⟩, ?_⟩
      rw [pH2, hkMap_mk]
      rfl
    · rintro ⟨w, hw⟩
      rw [← hw]
      obtain ⟨⟨x', y⟩, hxy, rfl⟩ := hk_induction w
      rw [pH2, hkMap_mk, fH3, hkMap_mk, hk_mk_eq_zero]
      refine ⟨-y, ?_⟩
      have := LinearMap.mem_ker.mp hxy
      rw [ctop_apply] at this
      show b2 (-y) = f3 x'
      rw [map_neg]
      exact neg_eq_of_add_eq_zero_left this
  · -- surjectivity onto `H³(Y)`
    intro z
    obtain ⟨y, hy, rfl⟩ := hk_induction z
    have h0 := Subsingleton.elim
      (Submodule.Quotient.mk ⟨y, hy⟩ : HK (ctop b2 f3) (0 : Y3 →ₗ[R] ZY)) 0
    rw [hk_mk_eq_zero] at h0
    obtain ⟨⟨x, y'⟩, hxy⟩ := h0
    rw [ctop_apply] at hxy
    refine ⟨Submodule.Quotient.mk ⟨x, LinearMap.mem_ker.mpr rfl⟩, ?_⟩
    rw [fH3, hkMap_mk, hk_mk_eq_mk]
    exact ⟨-y', by rw [map_neg, ← hxy]; abel⟩

end Cone

end ZInQ.Contrib.OneProof.Ms7Mx.E3.CentralFibre
