import ZInQKernel.Contrib.OneProof.RC.SamePlace.AtkinLehner
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.P2M.Sol.S_WeierstrassCurve_Affine_IsogenyHomDatum_exists_pointHom_comp_eq_of_ker_le_of_isCentred
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.P2M.Sol.S_WeierstrassCurve_Affine_algHom_ext_of_forall_restrictAlong_placeOfPoint_eq

/-! # Two separable seams with the same kernel differ by an automorphism of the target
(rc-same-place2, item 6 (a), D5: the X.W comparison, scoped stop)

Let `K` be algebraically closed. This file proves, **in every characteristic**:

* `algHom_ext_charFree`: two `K`-algebra maps `F' → K(W)` into the function field of an elliptic
  curve that restrict every point place (`ModelGeneric6.pointPlace`, read through the fixed gate)
  to the same place of `F'` are equal, if every place of `F'` is rational (the vendored
  characteristic-0 `algHom_ext_of_forall_restrictAlong_placeOfPoint_eq`, whose proof uses
  characteristic 0 only through a scoped `HasPrincipalDivisors` instance and the infinitude of
  `W(K)`; here `WeierstrassCurve.hasPrincipalDivisors_functionField_of_isElliptic` and
  `infinite_point`, from `x`-coordinates, replace them);
* `transl W R`: the vendored translation automorphism `Point.translateFF R` at the fixed gate;
  `transl_seam` (restricting the place of `Q` gives the place of `Q + R`; the vendored
  characteristic-free `kw_restrictAlong_translateFF_some_placeOfPoint_charFree`, and the `R = 0`
  case by `S13CIII.restrictAlong_algHomId`); the **translation group law** `transl_add`,
  `transl_zero`, and faithfulness `transl_eq_one_imp`;
* the **seam/translation compatibility** `transl_comp_sepSeam`: for a separable seam `S` with
  kernel `H` and `T ∈ H`, `transl T ∘ S.ι = S.ι`;
* **Artin + degree** `fieldRange_eq_fixedPoints_transl`: the image of `S.ι` is the fixed field of
  the translations by `H` (Mathlib's `FixedPoints.finrank_eq_card`, both of degree `n = Nat.card H`);
* `exists_algEquiv_of_sepSeam` and `exists_algEquiv_sepSeam_points`: for two separable seams
  `S₁ S₂ : SepSeam E H n` there is a `K`-algebra automorphism `σ` of the function field of
  `E' := E.cyclicQuotientCurve H n` with `S₂.ι ∘ σ = S₁.ι`, and then restricting the place of
  `S₂.g P` along `σ` gives the place of `S₁.g P`, for every `P` (so `σ` fixes the origin place).

**Scoped stop (stop rule 1).** The remaining input of D5's core is N34: *a `K`-algebra
automorphism of the function field of an elliptic curve `W` fixing the place of the origin is the
function-field map of a variable change `v` with `v • W = W`, with point formula
`changePoints W W v h`.* It is missing from the tree, but its main inputs are there: Tau Ceti computes the pole
spaces `L(n·O)` of `Affine.FunctionField` in any characteristic, in its own place framework, and
`ZInQ.Contrib.CMHeight62Full.exists_variableChange_of_poleSpaces` is the algebraic step; a bridge from the gate's places
to Tau Ceti's, and σ's action on the other places, are not built. The exact Prop is in docs/research/rc-same-place2.md (Open targets). With N34, D5's core
follows from `exists_algEquiv_sepSeam_points` and the injectivity of `pointPlace`.

Provenance: the adapted blocks carry provenance lines (vendored source files, line ranges, base
d87894014), among them the action of `H` (`translHom`, `translAction`); `infinite_point`, `exists_algEquiv_of_sepSeam` and
`exists_algEquiv_sepSeam_points` are on the spot (c). The manuscript does not state uniqueness of
separable quotients (tex 8487–8489, 9331–9339, 2943–2946). -/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace ZInQ.Manuscript.RC.SamePlace

open AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K]

section Ext

-- Adapted from `finite_setOf_ord_ne_zero_of_finiteDimensional` and
-- `no3ahbad_riqsucr_a1a_finite_ord_ne_zero` (ZInQKernel/Contrib/CloudB2X0Transitive/Vendor/AnthropicFLT/P2M/Sol/S_WeierstrassCurve_Affine_algHom_ext_of_forall_restrictAlong_placeOfPoint_eq.lean:822-886, base d87894014).
-- Source project: anthropics/fermats-last-theorem (commit 6e837e75355538c7f80bab5b956861e86c4eacc2),
-- Apache-2.0; notices in Vendor/AnthropicFLT/NOTICE.upstream and ATTRIBUTION.upstream.md, licence
-- Vendor/AnthropicFLT/LICENSE (under ZInQKernel/Contrib/CloudB2X0Transitive/).

theorem finite_ord_ne_zero (W : WeierstrassCurve K) [W.IsElliptic] (h : W.toAffine.FunctionField)
    (hne : h ≠ 0) : {P : W.toAffine.Point | (ModelGeneric6.pointPlace W P).ord h ≠ 0}.Finite := by
  haveI := W.hasPrincipalDivisors_functionField_of_isElliptic
  obtain ⟨D, hD, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) h hne
  have hfin : {v : Place K W.toAffine.FunctionField | v.ord h ≠ 0}.Finite := by
    refine (D.support.finite_toSet).subset ?_
    intro w hw
    have hw' : D w ≠ 0 := by rw [hD w]; exact hw
    exact Finsupp.mem_support_iff.mpr hw'
  letI := ModelGeneric6.gate W
  refine Set.Finite.of_finite_image (f := ModelGeneric6.pointPlace W) (hfin.subset ?_)
    (pointEquivPlace (W := W.toAffine)).injective.injOn
  rintro v ⟨P, hP, rfl⟩
  exact hP

/-- The points of an elliptic curve over an algebraically closed field form an infinite set (one
point above every `x`-coordinate). -/
theorem infinite_point (W : WeierstrassCurve K) [W.IsElliptic] : Infinite W.toAffine.Point := by
  have key : ∀ x : K, ∃ y : K, W.toAffine.Equation x y := by
    intro x
    let p : Polynomial K := Polynomial.C 1 * Polynomial.X ^ 2 +
      Polynomial.C (W.a₁ * x + W.a₃) * Polynomial.X +
      Polynomial.C (-(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆))
    have hdeg : p.degree ≠ 0 := by
      rw [Polynomial.degree_quadratic one_ne_zero]
      decide
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p hdeg
    refine ⟨y, ?_⟩
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [p, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hy
    change y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆
    linear_combination hy
  choose y hy using key
  refine Infinite.of_injective
    (fun x => (Point.some x (y x) (equation_iff_nonsingular.mp (hy x)) : W.toAffine.Point)) ?_
  intro a b hab
  simp only [Point.some.injEq] at hab
  exact hab.1

-- Adapted from `no3ahbad_riqsucr_a1a_exists_residue`, `..._ord_sub_pos_of_pos` and
-- `..._algHom_ext_of_restrictAlong_placeOfPoint_eq` (ZInQKernel/Contrib/CloudB2X0Transitive/Vendor/AnthropicFLT/P2M/Sol/S_WeierstrassCurve_Affine_algHom_ext_of_forall_restrictAlong_placeOfPoint_eq.lean:894-976, base d87894014), with
-- `ModelGeneric6.pointPlace` for `placeOfPoint` and without `CharZero`.
-- Source project: anthropics/fermats-last-theorem (commit 6e837e75355538c7f80bab5b956861e86c4eacc2),
-- Apache-2.0; notices in Vendor/AnthropicFLT/NOTICE.upstream and ATTRIBUTION.upstream.md, licence
-- Vendor/AnthropicFLT/LICENSE (under ZInQKernel/Contrib/CloudB2X0Transitive/).
theorem exists_residue' {F' : Type*} [Field F'] [Algebra K F'] (w : Place K F')
    (hsurj : w.IsRational) (f : F') (hf : w.ord f ≥ 0) :
    ∃ c : K, f = algebraMap K F' c ∨ w.ord (f - algebraMap K F' c) > 0 := by
  rcases eq_or_ne f 0 with rfl | hf0
  · exact ⟨0, Or.inl (algebraMap K F').map_zero.symm⟩
  refine ⟨w.evalAt f, ?_⟩
  rcases eq_or_ne (f - algebraMap K F' (w.evalAt f)) 0 with heq | hne
  · exact Or.inl (sub_eq_zero.mp heq)
  · exact Or.inr
      (P2MW.S_WeierstrassCurve_Affine_algHom_ext_of_forall_restrictAlong_placeOfPoint_eq.AlgebraicCurve.Place.ord_sub_evalAt_pos
        w hsurj (w.mem_of_ord_nonneg hf0 hf) hne)

theorem ord_sub_pos_of_pos' {L : Type*} [Field L] [Algebra K L]
    (v : Place K L) {a b : L} (ha : v.ord a > 0) (hb : v.ord b > 0) (hab : a ≠ b) :
    v.ord (a - b) > 0 := by
  have ha0 : a ≠ 0 := fun h => absurd (h ▸ ha) (by simp [v.ord_zero])
  have hb0 : b ≠ 0 := fun h => absurd (h ▸ hb) (by simp [v.ord_zero])
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hval : v.adicValuation (a - b) ≤ max (v.adicValuation a) (v.adicValuation b) := by
    have h := v.adicValuation.map_add a (-b)
    rwa [← sub_eq_add_neg, Valuation.map_neg] at h
  rcases max_cases (v.adicValuation a) (v.adicValuation b) with ⟨hmax, -⟩ | ⟨hmax, -⟩ <;>
    rw [hmax] at hval
  · have := (WithZero.log_le_log (v.adicValuation_ne_zero hne)
      (v.adicValuation_ne_zero ha0)).mpr hval
    simp only [Place.ord] at ha ⊢; omega
  · have := (WithZero.log_le_log (v.adicValuation_ne_zero hne)
      (v.adicValuation_ne_zero hb0)).mpr hval
    simp only [Place.ord] at hb ⊢; omega

/-- **Characteristic-free extensionality of maps into the function field of an elliptic curve**
(characteristic-free restatement of the vendored `algHom_ext_of_forall_restrictAlong_placeOfPoint_eq`,
at the fixed gate). -/
theorem algHom_ext_charFree (W : WeierstrassCurve K) [W.IsElliptic]
    {F' : Type*} [Field F'] [Algebra K F'] (hrat : ∀ w : Place K F', w.IsRational)
    (φ₁ φ₂ : F' →ₐ[K] W.toAffine.FunctionField)
    (hφ₁ : φ₁.toRingHom.IsIntegral) (hφ₂ : φ₂.toRingHom.IsIntegral)
    (hres : ∀ P : W.toAffine.Point,
      (ModelGeneric6.pointPlace W P).restrictAlong φ₁ hφ₁ =
        (ModelGeneric6.pointPlace W P).restrictAlong φ₂ hφ₂) :
    φ₁ = φ₂ := by
  haveI := infinite_point W
  ext f
  by_contra hne
  have hne' : φ₁ f - φ₂ f ≠ 0 := sub_ne_zero.mpr hne
  have hfin := finite_ord_ne_zero W (φ₁ f - φ₂ f) hne'
  have hpoles : {P : W.toAffine.Point |
      ((ModelGeneric6.pointPlace W P).restrictAlong φ₁ hφ₁).ord f < 0}.Finite := by
    rcases eq_or_ne (φ₁ f) 0 with h0 | h0
    · exact absurd (by
        have hf0 : f = 0 := φ₁.injective (by simp [h0])
        simp [hf0]) hne'
    · refine (finite_ord_ne_zero W (φ₁ f) h0).subset ?_
      intro P hP
      simp only [Set.mem_setOf_eq] at hP ⊢
      rw [Place.ord_restrictAlong φ₁ hφ₁ (ModelGeneric6.pointPlace W P) f]
      exact ne_of_lt (mul_neg_of_pos_of_neg (by
        unfold Place.ramificationIndexAlong
        letI := algebraAlong φ₁; haveI := isScalarTower_along φ₁
        haveI := isIntegral_along φ₁ hφ₁
        exact_mod_cast (ModelGeneric6.pointPlace W P).ramificationIndex_pos (F := F')) hP)
  have hcofin : {P : W.toAffine.Point |
      (ModelGeneric6.pointPlace W P).ord (φ₁ f - φ₂ f) > 0}ᶜ ⊆
      {P | ((ModelGeneric6.pointPlace W P).restrictAlong φ₁ hφ₁).ord f < 0} := by
    intro P hP
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at hP ⊢
    by_contra hge
    simp only [not_lt] at hge
    obtain ⟨c, hc⟩ := exists_residue'
      ((ModelGeneric6.pointPlace W P).restrictAlong φ₁ hφ₁) (hrat _) f hge
    rcases hc with heq | hc
    · exact absurd (heq ▸ (φ₁.commutes c).trans (φ₂.commutes c).symm) hne
    have h1 := P2MW.S_WeierstrassCurve_Affine_algHom_ext_of_forall_restrictAlong_placeOfPoint_eq.WeierstrassCurve.KwNo3aHbadRiqsucrA1a.no3ahbad_riqsucr_a1a_ord_pos_of_restrictAlong_ord_pos
      φ₁ hφ₁ (ModelGeneric6.pointPlace W P) f c hc
    have h2 := P2MW.S_WeierstrassCurve_Affine_algHom_ext_of_forall_restrictAlong_placeOfPoint_eq.WeierstrassCurve.KwNo3aHbadRiqsucrA1a.no3ahbad_riqsucr_a1a_ord_pos_of_restrictAlong_ord_pos
      φ₂ hφ₂ (ModelGeneric6.pointPlace W P) f c (hres P ▸ hc)
    have h12 := ord_sub_pos_of_pos' (ModelGeneric6.pointPlace W P) h1 h2
      (fun heq => hne (sub_left_inj.mp heq))
    simp only [sub_sub_sub_cancel_right] at h12
    exact absurd h12 (not_lt.mpr hP)
  have hcof_fin : {P : W.toAffine.Point |
      (ModelGeneric6.pointPlace W P).ord (φ₁ f - φ₂ f) > 0}ᶜ.Finite :=
    hpoles.subset hcofin
  have hset_fin : (Set.univ : Set W.toAffine.Point).Finite := by
    rw [← Set.compl_union_self {P | (ModelGeneric6.pointPlace W P).ord (φ₁ f - φ₂ f) > 0}]
    exact hcof_fin.union (hfin.subset (fun P hP => ne_of_gt hP))
  exact (infinite_point W).not_finite (Set.finite_univ_iff.mp hset_fin)

/-- Every place of the function field of an elliptic curve over `K` is rational. -/
theorem isRational_place (W : WeierstrassCurve K) [W.IsElliptic]
    (w : Place K W.toAffine.FunctionField) : w.IsRational :=
  letI := ModelGeneric6.gate W
  P2MW.S_WeierstrassCurve_Affine_IsogenyHomDatum_exists_pointHom_comp_eq_of_ker_le_of_isCentred.S13CIII.isRational_of_deg_eq_one
    w (GenusOnePlaceGate.deg_eq_one w)

end Ext

section Transl

-- The block `transl_add` … `transl_eq_one_imp` is adapted from `τ_add`, `τ_zero` and `τ_eq_one_imp`
-- (ZInQKernel/Contrib/CloudB2X0Transitive/Vendor/AnthropicFLT/P2M/Sol/S_WeierstrassCurve_Affine_IsogenyHomDatum_exists_pointHom_comp_eq_of_ker_le_of_isCentred.lean:194-230, base d87894014), with `transl` for `τ` and `algHom_ext_charFree`.
-- Source project: anthropics/fermats-last-theorem (commit 6e837e75355538c7f80bab5b956861e86c4eacc2),
-- Apache-2.0; notices in Vendor/AnthropicFLT/NOTICE.upstream and ATTRIBUTION.upstream.md, licence
-- Vendor/AnthropicFLT/LICENSE (under ZInQKernel/Contrib/CloudB2X0Transitive/).

variable (W : WeierstrassCurve K) [W.IsElliptic]

/-- The vendored translation automorphism `Point.translateFF R` of the function field, at the
fixed gate `ModelGeneric6.gate W`. -/
def transl (R : W.toAffine.Point) : W.toAffine.FunctionField ≃ₐ[K] W.toAffine.FunctionField :=
  letI := ModelGeneric6.gate W
  haveI := ModelGeneric6.gate_isCentred W
  haveI := ModelGeneric6.gate_abel W
  P2MW.S_WeierstrassCurve_Affine_exists_algEquiv_restrictAlong_placeOfPoint_eq_add.WeierstrassCurve.Affine.Point.translateFF R

theorem algEquiv_isIntegral' {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra K B]
    (e : A ≃ₐ[K] B) : e.toAlgHom.toRingHom.IsIntegral :=
  RingHom.isIntegral_of_surjective _ e.surjective
/-- **Characteristic-free restatement**, at the fixed gate with the witness `transl W R`, of the vendored `WeierstrassCurve.Affine.exists_algEquiv_restrictAlong_placeOfPoint_eq_add` (which assumes `CharZero`): restricting the place of `Q` along `transl W R` gives the place of `Q + R`. -/
theorem transl_seam (R Q : W.toAffine.Point) :
    (ModelGeneric6.pointPlace W Q).restrictAlong (transl W R).toAlgHom
        (algEquiv_isIntegral' (transl W R)) =
      ModelGeneric6.pointPlace W (Q + R) := by
  letI := ModelGeneric6.gate W
  haveI := ModelGeneric6.gate_isCentred W
  haveI := ModelGeneric6.gate_abel W
  cases R with
  | zero =>
    rw [show (Point.zero : W.toAffine.Point) = 0 from rfl, add_zero]
    exact P2MW.S_WeierstrassCurve_Affine_IsogenyHomDatum_exists_pointHom_comp_eq_of_ker_le_of_isCentred.S13CIII.restrictAlong_algHomId _ _
  | some a b h =>
    exact P2MW.S_WeierstrassCurve_Affine_exists_algEquiv_restrictAlong_placeOfPoint_eq_add.WeierstrassCurve.Affine.kw_restrictAlong_translateFF_some_placeOfPoint_charFree h Q

theorem pointPlace_injective : Function.Injective (ModelGeneric6.pointPlace W) :=
  letI := ModelGeneric6.gate W
  (pointEquivPlace (W := W.toAffine)).injective

theorem transl_add (S T : W.toAffine.Point) : transl W (S + T) = transl W S * transl W T := by
  apply AlgEquiv.ext
  intro f
  have hint : ((transl W S).toAlgHom.comp (transl W T).toAlgHom).toRingHom.IsIntegral :=
    RingHom.IsIntegral.trans _ _ (algEquiv_isIntegral' (transl W T))
      (algEquiv_isIntegral' (transl W S))
  have key : (transl W (S + T)).toAlgHom = (transl W S).toAlgHom.comp (transl W T).toAlgHom := by
    refine algHom_ext_charFree W (isRational_place W) _ _ (algEquiv_isIntegral' _) hint
      (fun P => ?_)
    rw [transl_seam, ← Place.restrictAlong_restrictAlong (transl W T).toAlgHom
      (transl W S).toAlgHom (algEquiv_isIntegral' _) (algEquiv_isIntegral' _) hint,
      transl_seam, transl_seam, add_assoc]
  exact DFunLike.congr_fun key f

theorem transl_zero : transl W 0 = 1 := by
  apply AlgEquiv.ext
  intro f
  have key : (transl W 0).toAlgHom =
      (1 : W.toAffine.FunctionField ≃ₐ[K] W.toAffine.FunctionField).toAlgHom := by
    refine algHom_ext_charFree W (isRational_place W) _ _ (algEquiv_isIntegral' _)
      (algEquiv_isIntegral' _) (fun P => ?_)
    rw [transl_seam, add_zero]
    exact (P2MW.S_WeierstrassCurve_Affine_IsogenyHomDatum_exists_pointHom_comp_eq_of_ker_le_of_isCentred.S13CIII.restrictAlong_algHomId _ _).symm
  exact DFunLike.congr_fun key f

theorem transl_eq_one_imp {T : W.toAffine.Point} (h : transl W T = 1) : T = 0 := by
  have h1 := transl_seam W T 0
  have h2 : (ModelGeneric6.pointPlace W 0).restrictAlong (transl W T).toAlgHom
      (algEquiv_isIntegral' _) = ModelGeneric6.pointPlace W 0 := by
    have : (transl W T).toAlgHom = AlgHom.id K W.toAffine.FunctionField := by rw [h]; rfl
    simp only [this]
    exact P2MW.S_WeierstrassCurve_Affine_IsogenyHomDatum_exists_pointHom_comp_eq_of_ker_le_of_isCentred.S13CIII.restrictAlong_algHomId _ _
  rw [h2, zero_add] at h1
  exact (pointPlace_injective W h1).symm

end Transl

section Artin

-- The blocks `translHom` … `mem_fixedPoints_transl_iff`, `transl_comp_sepSeam`, `fieldRange_le_fixedPoints_transl`,
-- `fieldRange_eq_fixedPoints_transl` and `range_le_of_sepSeam` are adapted from `kerActHom` …
-- `mem_fixedPoints_iff`, `τ_comp_eq_of_ker`, `fieldRange_le_fixedPoints`, `fieldRange_eq_fixedPoints` and
-- `psi_range_le` (ZInQKernel/Contrib/CloudB2X0Transitive/Vendor/AnthropicFLT/P2M/Sol/S_WeierstrassCurve_Affine_IsogenyHomDatum_exists_pointHom_comp_eq_of_ker_le_of_isCentred.lean:232-341, base d87894014), with the kernel `H` of a separable seam and
-- `SepSeam.seam` for the norm-formula point map.
-- Source project: anthropics/fermats-last-theorem (commit 6e837e75355538c7f80bab5b956861e86c4eacc2),
-- Apache-2.0; notices in Vendor/AnthropicFLT/NOTICE.upstream and ATTRIBUTION.upstream.md, licence
-- Vendor/AnthropicFLT/LICENSE (under ZInQKernel/Contrib/CloudB2X0Transitive/).

variable {E : WeierstrassCurve K} [E.IsElliptic] (H : AddSubgroup E.toAffine.Point)

/-- The translation action of `H` on the function field of `E`. -/
def translHom : Multiplicative H →* (E.toAffine.FunctionField ≃ₐ[K] E.toAffine.FunctionField) where
  toFun T := transl E ((Multiplicative.toAdd T : H) : E.toAffine.Point)
  map_one' := by
    show transl E ((Multiplicative.toAdd 1 : H) : E.toAffine.Point) = 1
    rw [toAdd_one]
    exact transl_zero E
  map_mul' S T := by
    show transl E (((Multiplicative.toAdd (S * T)) : H) : E.toAffine.Point) = _
    rw [toAdd_mul, AddSubgroup.coe_add, transl_add]

theorem translHom_injective : Function.Injective (translHom H) := by
  rw [injective_iff_map_eq_one]
  intro T hT
  have h0 : ((Multiplicative.toAdd T : H) : E.toAffine.Point) = 0 := transl_eq_one_imp E hT
  have : Multiplicative.toAdd T = (0 : H) := Subtype.ext h0
  exact Multiplicative.toAdd.injective this

/-- The translation action of `H` as a `MulSemiringAction` (local instance below). -/
abbrev translAction : MulSemiringAction (Multiplicative H) E.toAffine.FunctionField :=
  MulSemiringAction.compHom _ (translHom H)

theorem translFaithful :
    letI := translAction H
    FaithfulSMul (Multiplicative H) E.toAffine.FunctionField :=
  letI := translAction H
  ⟨fun h => translHom_injective H (AlgEquiv.ext h)⟩

theorem mem_fixedPoints_transl_iff (f : E.toAffine.FunctionField) :
    letI := translAction H
    f ∈ FixedPoints.subfield (Multiplicative H) E.toAffine.FunctionField ↔
      ∀ T ∈ H, transl E T f = f := by
  letI := translAction H
  constructor
  · intro hf T hT
    exact hf (Multiplicative.ofAdd (⟨T, hT⟩ : H))
  · intro hf g
    exact hf ((Multiplicative.toAdd g : H) : E.toAffine.Point) (Multiplicative.toAdd g).2

variable {n : ℕ}

/-- **The seam/translation compatibility**: translation by a point of the kernel of a separable
seam fixes the image of its function-field map. -/
theorem transl_comp_sepSeam (S : SepSeam E H n) {T : E.toAffine.Point} (hT : T ∈ H) :
    (transl E T).toAlgHom.comp S.ι = S.ι := by
  letI := S.elliptic
  have hint : ((transl E T).toAlgHom.comp S.ι).toRingHom.IsIntegral :=
    RingHom.IsIntegral.trans _ _ S.isIntegral (algEquiv_isIntegral' _)
  refine algHom_ext_charFree E (isRational_place _) _ _ hint S.isIntegral (fun P => ?_)
  rw [← Place.restrictAlong_restrictAlong S.ι (transl E T).toAlgHom S.isIntegral
    (algEquiv_isIntegral' _) hint, transl_seam, S.seam, S.seam, map_add]
  have hgT : S.g T = 0 := by
    rw [← AddMonoidHom.mem_ker, S.ker]
    exact hT
  rw [hgT, add_zero]

theorem fieldRange_le_fixedPoints_transl (S : SepSeam E H n) :
    letI := translAction H
    S.ι.fieldRange.toSubfield ≤ FixedPoints.subfield (Multiplicative H) E.toAffine.FunctionField := by
  letI := translAction H
  intro f hf
  rw [mem_fixedPoints_transl_iff]
  intro T hT
  obtain ⟨g, rfl⟩ : ∃ g, S.ι g = f := by
    simpa [AlgHom.fieldRange, IntermediateField.mem_toSubfield] using hf
  exact DFunLike.congr_fun (transl_comp_sepSeam H S hT) g

/-- **Artin + degree**: the image of the function-field map of a separable seam with kernel `H`
of order `n` is the fixed field of the translations by `H`. -/
theorem fieldRange_eq_fixedPoints_transl (hn : n ≠ 0) (hcard : Nat.card H = n)
    (S : SepSeam E H n) :
    letI := translAction H
    S.ι.fieldRange.toSubfield = FixedPoints.subfield (Multiplicative H) E.toAffine.FunctionField := by
  letI := translAction H
  haveI := translFaithful H
  haveI : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hn)
  letI : Fintype (Multiplicative H) := Fintype.ofFinite _
  set A : Subfield E.toAffine.FunctionField := S.ι.fieldRange.toSubfield with hA
  set B : Subfield E.toAffine.FunctionField :=
    FixedPoints.subfield (Multiplicative H) E.toAffine.FunctionField with hB
  have hAB : A ≤ B := fieldRange_le_fixedPoints_transl H S
  have hcard' : Fintype.card (Multiplicative H) = n := by
    rw [← Nat.card_eq_fintype_card,
      Nat.card_congr (Multiplicative.toAdd : Multiplicative H ≃ _), hcard]
  have hfA : Module.finrank A E.toAffine.FunctionField = n := by
    rw [hA, P2MW.S_WeierstrassCurve_Affine_IsogenyHomDatum_exists_pointHom_comp_eq_of_ker_le_of_isCentred.S13CIII.finrank_toSubfield_eq,
      ← P2MW.S_WeierstrassCurve_Affine_IsogenyHomDatum_exists_pointHom_comp_eq_of_ker_le_of_isCentred.S13CIII.finrankAlong_eq_finrank_fieldRange,
      S.finrank]
  have hfB : Module.finrank B E.toAffine.FunctionField = n := by
    rw [hB, FixedPoints.finrank_eq_card (Multiplicative H) E.toAffine.FunctionField, hcard']
  have htower := Subfield.relfinrank_mul_finrank_top hAB
  rw [hfA, hfB] at htower
  have hrel : Subfield.relfinrank A B = 1 :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn) (htower.trans (one_mul _).symm)
  exact le_antisymm hAB (Subfield.relfinrank_eq_one_iff.mp hrel)

theorem range_le_of_sepSeam (hn : n ≠ 0) (hcard : Nat.card H = n) (S₁ S₂ : SepSeam E H n) :
    S₁.ι.range ≤ S₂.ι.range := by
  intro f hf
  obtain ⟨g, rfl⟩ := (AlgHom.mem_range S₁.ι).mp hf
  have h1 : S₁.ι g ∈ S₁.ι.fieldRange.toSubfield := by
    simp [AlgHom.fieldRange, IntermediateField.mem_toSubfield]
  rw [fieldRange_eq_fixedPoints_transl H hn hcard S₁,
    ← fieldRange_eq_fixedPoints_transl H hn hcard S₂] at h1
  obtain ⟨g', hg'⟩ : ∃ g', S₂.ι g' = S₁.ι g := by
    simpa [AlgHom.fieldRange] using h1
  exact (AlgHom.mem_range S₂.ι).mpr ⟨g', hg'⟩

/-- **Two separable seams with the same kernel differ by an automorphism of the target's function
field**: `S₂.ι ∘ σ = S₁.ι` for a `K`-algebra automorphism `σ`. -/
theorem exists_algEquiv_of_sepSeam (hn : n ≠ 0) (hcard : Nat.card H = n) (S₁ S₂ : SepSeam E H n) :
    ∃ σ : (E.cyclicQuotientCurve H n).toAffine.FunctionField ≃ₐ[K]
        (E.cyclicQuotientCurve H n).toAffine.FunctionField,
      S₂.ι.comp σ.toAlgHom = S₁.ι := by
  obtain ⟨σ, hσ⟩ := P2MW.S_WeierstrassCurve_Affine_IsogenyHomDatum_exists_pointHom_comp_eq_of_ker_le_of_isCentred.S13CIII.exists_factor_of_range_le
    S₂.ι S₁.ι (range_le_of_sepSeam H hn hcard S₁ S₂)
  obtain ⟨τ, hτ⟩ := P2MW.S_WeierstrassCurve_Affine_IsogenyHomDatum_exists_pointHom_comp_eq_of_ker_le_of_isCentred.S13CIII.exists_factor_of_range_le
    S₁.ι S₂.ι (range_le_of_sepSeam H hn hcard S₂ S₁)
  have h1 : σ.comp τ = AlgHom.id K _ := by
    apply AlgHom.ext
    intro x
    have := DFunLike.congr_fun (congrArg (fun φ => φ.comp τ) hσ) x
    simp only [AlgHom.comp_apply] at this
    have e : S₂.ι (σ (τ x)) = S₂.ι x := by
      rw [this, ← AlgHom.comp_apply S₁.ι τ, hτ]
    exact S₂.ι.toRingHom.injective e
  have h2 : τ.comp σ = AlgHom.id K _ := by
    apply AlgHom.ext
    intro x
    have := DFunLike.congr_fun (congrArg (fun φ => φ.comp σ) hτ) x
    simp only [AlgHom.comp_apply] at this
    have e : S₁.ι (τ (σ x)) = S₁.ι x := by
      rw [this, ← AlgHom.comp_apply S₂.ι σ, hσ]
    exact S₁.ι.toRingHom.injective e
  exact ⟨AlgEquiv.ofAlgHom σ τ h1 h2, hσ⟩

/-- **The place-level form**: with `σ` as in `exists_algEquiv_of_sepSeam`, restricting the place of
`S₂.g P` along `σ` gives the place of `S₁.g P`, for every `P`. -/
theorem exists_algEquiv_sepSeam_points (hn : n ≠ 0) (hcard : Nat.card H = n)
    (S₁ S₂ : SepSeam E H n) :
    ∃ σ : (E.cyclicQuotientCurve H n).toAffine.FunctionField ≃ₐ[K]
        (E.cyclicQuotientCurve H n).toAffine.FunctionField,
      S₂.ι.comp σ.toAlgHom = S₁.ι ∧ ∀ P : E.toAffine.Point,
        letI := S₁.elliptic
        (ModelGeneric6.pointPlace _ (S₂.g P)).restrictAlong σ.toAlgHom (algEquiv_isIntegral' σ) =
          ModelGeneric6.pointPlace _ (S₁.g P) := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_of_sepSeam H hn hcard S₁ S₂
  refine ⟨σ, hσ, fun P => ?_⟩
  letI := S₁.elliptic
  have hint : (S₂.ι.comp σ.toAlgHom).toRingHom.IsIntegral :=
    RingHom.IsIntegral.trans _ _ (algEquiv_isIntegral' σ) S₂.isIntegral
  have h2 := S₂.seam P
  have h1 := S₁.seam P
  rw [← h2, Place.restrictAlong_restrictAlong σ.toAlgHom S₂.ι (algEquiv_isIntegral' σ)
    S₂.isIntegral hint, ← h1]
  exact P2MW.S_WeierstrassCurve_Affine_IsogenyHomDatum_exists_pointHom_comp_eq_of_ker_le_of_isCentred.S13CIII.restrictAlong_congr hσ hint S₁.isIntegral _

end Artin

end ZInQ.Manuscript.RC.SamePlace
#print axioms ZInQ.Manuscript.RC.SamePlace.finite_ord_ne_zero
#print axioms ZInQ.Manuscript.RC.SamePlace.infinite_point
#print axioms ZInQ.Manuscript.RC.SamePlace.algHom_ext_charFree
#print axioms ZInQ.Manuscript.RC.SamePlace.isRational_place
#print axioms ZInQ.Manuscript.RC.SamePlace.transl
#print axioms ZInQ.Manuscript.RC.SamePlace.transl_seam
#print axioms ZInQ.Manuscript.RC.SamePlace.transl_add
#print axioms ZInQ.Manuscript.RC.SamePlace.transl_zero
#print axioms ZInQ.Manuscript.RC.SamePlace.transl_eq_one_imp
#print axioms ZInQ.Manuscript.RC.SamePlace.translHom
#print axioms ZInQ.Manuscript.RC.SamePlace.translHom_injective
#print axioms ZInQ.Manuscript.RC.SamePlace.transl_comp_sepSeam
#print axioms ZInQ.Manuscript.RC.SamePlace.fieldRange_eq_fixedPoints_transl
#print axioms ZInQ.Manuscript.RC.SamePlace.range_le_of_sepSeam
#print axioms ZInQ.Manuscript.RC.SamePlace.exists_algEquiv_of_sepSeam
#print axioms ZInQ.Manuscript.RC.SamePlace.exists_algEquiv_sepSeam_points
#print axioms ZInQ.Manuscript.RC.SamePlace.exists_residue'
#print axioms ZInQ.Manuscript.RC.SamePlace.ord_sub_pos_of_pos'
#print axioms ZInQ.Manuscript.RC.SamePlace.algEquiv_isIntegral'
#print axioms ZInQ.Manuscript.RC.SamePlace.pointPlace_injective
#print axioms ZInQ.Manuscript.RC.SamePlace.translAction
#print axioms ZInQ.Manuscript.RC.SamePlace.translFaithful
#print axioms ZInQ.Manuscript.RC.SamePlace.mem_fixedPoints_transl_iff
#print axioms ZInQ.Manuscript.RC.SamePlace.fieldRange_le_fixedPoints_transl
