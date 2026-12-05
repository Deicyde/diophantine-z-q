import ZInQKernel.Contrib.LocalCoh.KumUr
import ZInQKernel.Contrib.LocalCoh.FrobBridge

/-!
# Transport along a change of variables; the good-reduction adapter (lane C, R5)

For a field `F`, a Weierstrass curve `B/F` and a change of variables `C`:

* `vcPointCoeff` (definition): `(C • B)(Fˢ) ≃+ B(Fˢ)`, Galois-equivariant (`vcPointCoeff_smul`)
  and compatible with the inclusions of the `F`-points (`vcPointCoeff_base`), from Tau Ceti's
  `pointEquivVariableChange`;
* `vcH1Equiv` (definition): `H¹(F, (C • B)[m]) ≃+ H¹(F, B[m])`, carrying Kummer classes to Kummer
  classes (`vcH1Equiv_kummerMap`) and unramified classes onto unramified classes
  (`vcH1Equiv_mem_unramified_iff`);
* `isIntegral_of_mem` and `isElliptic_integralModel_of_valuation_Δ` (PROVED): Tau Ceti's
  integral-model classes from integral coefficients and a unit discriminant;
* **`range_kummerMap_eq_unramifiedTorsionCohomology_of_goodReductionV`** (PROVED): the shared lemma
  for any `B/K_v` with Disk's `GoodReductionV B` (`v ∤ 2`).

Kinds: definitions and PROVED theorems. Counted inputs as in `KumUr`.
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

open TauCeti TauCeti.ContCohomology WeierstrassCurve ValuativeRel

section Transport

open scoped Classical

variable {F : Type} [Field F] (B : WeierstrassCurve F) (C : VariableChange F)

/-- The change of variables on the points over `Fˢ`. -/
def vcPointCoeff : (C • B).PointCoeff ≃+ B.PointCoeff :=
  (C • B).pointCoeffEquiv.symm.trans
    ((B.pointEquivVariableChange (SeparableClosure F) C).trans B.pointCoeffEquiv)

theorem vcPointCoeff_smul (σ : AbsoluteGaloisGroup F) (P : (C • B).PointCoeff) :
    vcPointCoeff B C (σ • P) = σ • vcPointCoeff B C P := by
  simp only [vcPointCoeff, AddEquiv.trans_apply]
  rw [pointCoeffEquiv_symm_smul, ← map_pointEquivVariableChange, smul_pointCoeffEquiv]

theorem vcPointCoeff_base (P : (C • B).toAffine.Point) :
    vcPointCoeff B C ((C • B).basePointCoeff P) =
      B.basePointCoeff (Affine.Point.addEquivVariableChange B C P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, map_zero]
  · rw [basePointCoeff_some, Affine.Point.coe_addEquivVariableChange,
      Affine.Point.equivVariableChange_some, basePointCoeff_some]
    simp only [vcPointCoeff, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    congr 1
    refine (pointEquivVariableChange_some _ _ _ _).trans ?_
    simp [VariableChange.baseChange]

/-- The change of variables on the `m`-torsion over `Fˢ`. -/
def vcTors (m : ℕ) : (C • B).TorsionCoeff m ≃+ B.TorsionCoeff m :=
  AddEquiv.torsionByCongr (vcPointCoeff B C) m

theorem vcTors_smul (m : ℕ) (σ : AbsoluteGaloisGroup F) (t : (C • B).TorsionCoeff m) :
    vcTors B C m (σ • t) = σ • vcTors B C m t :=
  Subtype.ext (vcPointCoeff_smul B C σ t)

/-- The change of variables on `H¹(F, −[m])`. -/
def vcH1Equiv (m : ℕ) :
    H1 (AbsoluteGaloisGroup F) ((C • B).TorsionCoeff m) ≃+ H1 (AbsoluteGaloisGroup F) (B.TorsionCoeff m) :=
  explicitMap1Equiv _ _ _ _ (ContinuousMulEquiv.refl _) (vcTors B C m)
    continuous_of_discreteTopology continuous_of_discreteTopology
    (fun σ t => vcTors_smul B C m σ t)

/-- **Kummer classes go to Kummer classes.** PROVED. -/
theorem vcH1Equiv_kummerMap [(C • B).IsElliptic] [B.IsElliptic] (m : ℕ) (hm : IsUnit (m : F))
    (P : (C • B).toAffine.Point) :
    vcH1Equiv B C m ((C • B).kummerMap m hm P) =
      B.kummerMap m hm (Affine.Point.addEquivVariableChange B C P) := by
  obtain ⟨Q, hQ⟩ := ((C • B).kummerShortExact m hm).proj_surjective ((C • B).basePointCoeff P)
  have hQ : m • Q = (C • B).basePointCoeff P := hQ
  have hQ' : m • vcPointCoeff B C Q = B.basePointCoeff (Affine.Point.addEquivVariableChange B C P) := by
    rw [← map_nsmul, hQ, vcPointCoeff_base]
  rw [kummerMap_eq_H1pi hm hQ, kummerMap_eq_H1pi hm hQ', vcH1Equiv]
  erw [explicitMap1Equiv_apply, explicitMap1_mk]
  congr 1
  apply Subtype.ext
  funext σ
  erw [cocyclesMap1_apply]
  apply Subtype.ext
  change vcPointCoeff B C ((kummerCocycle hQ σ : (C • B).TorsionCoeff m) : (C • B).PointCoeff) = _
  rw [coe_kummerCocycle, coe_kummerCocycle, map_sub, vcPointCoeff_smul]

end Transport

section Unramified

open scoped Classical

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (B : WeierstrassCurve F) (C : VariableChange F)

omit [IsNonarchimedeanLocalField F] in
/-- A cocycle class is unramified iff the cocycle restricted to inertia is a coboundary. -/
theorem mem_unramified_iff_B1 (W : WeierstrassCurve F) [IsNonarchimedeanLocalField F] (m : ℕ)
    (z : Z1 (AbsoluteGaloisGroup F) (W.TorsionCoeff m)) :
    (z : H1 (AbsoluteGaloisGroup F) (W.TorsionCoeff m)) ∈ W.unramifiedTorsionCohomology m ↔
      (fun h : ↥(Subgroup.map (absoluteGaloisGroupRestrictEquiv F).toMonoidHom
        (inertiaSubgroup F)) => (z : AbsoluteGaloisGroup F → W.TorsionCoeff m) h) ∈
        B1 _ (W.TorsionCoeff m) := by
  rw [mem_unramifiedTorsionCohomology_iff]
  erw [explicitRes1_mk, H1pi_eq_zero_iff]
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `vcH1Equiv` on a cocycle class: the class of the transported cocycle. -/
theorem vcH1Equiv_mk (m : ℕ) (c : Z1 (AbsoluteGaloisGroup F) ((C • B).TorsionCoeff m)) :
    ∃ c' : Z1 (AbsoluteGaloisGroup F) (B.TorsionCoeff m),
      vcH1Equiv B C m (c : H1 (AbsoluteGaloisGroup F) ((C • B).TorsionCoeff m)) = c' ∧
        ∀ σ, (c' : AbsoluteGaloisGroup F → B.TorsionCoeff m) σ =
          vcTors B C m ((c : AbsoluteGaloisGroup F → (C • B).TorsionCoeff m) σ) := by
  refine ⟨cocyclesMap1 _ _ _ _ (ContinuousMulEquiv.refl (AbsoluteGaloisGroup F) :
    AbsoluteGaloisGroup F →ₜ* AbsoluteGaloisGroup F) (vcTors B C m).toAddMonoidHom
    continuous_of_discreteTopology (fun σ t => vcTors_smul B C m σ t) c, ?_, fun σ => ?_⟩
  · rw [vcH1Equiv]
    erw [explicitMap1Equiv_apply, explicitMap1_mk]
  · erw [cocyclesMap1_apply]
    rfl

/-- **Unramified classes go onto unramified classes.** PROVED. -/
theorem vcH1Equiv_mem_unramified_iff (m : ℕ)
    (x : H1 (AbsoluteGaloisGroup F) ((C • B).TorsionCoeff m)) :
    vcH1Equiv B C m x ∈ B.unramifiedTorsionCohomology m ↔
      x ∈ (C • B).unramifiedTorsionCohomology m := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨c', e, hc'⟩ := vcH1Equiv_mk B C m c
  have e' : vcH1Equiv B C m (QuotientAddGroup.mk c) = (c' : H1 _ _) := e
  rw [e', mem_unramified_iff_B1, mem_unramified_iff_B1]
  have hI : ∀ (h : ↥(Subgroup.map (absoluteGaloisGroupRestrictEquiv F).toMonoidHom
      (inertiaSubgroup F))) (t : (C • B).TorsionCoeff m),
      vcTors B C m ((ContinuousMulEquiv.refl _ h) • t) = h • vcTors B C m t :=
    fun h t => vcTors_smul B C m (h : AbsoluteGaloisGroup F) t
  have hfun : (fun h : ↥(Subgroup.map (absoluteGaloisGroupRestrictEquiv F).toMonoidHom
      (inertiaSubgroup F)) => (c' : AbsoluteGaloisGroup F → B.TorsionCoeff m) h) =
      fun h => vcTors B C m ((fun h' : ↥(Subgroup.map
        (absoluteGaloisGroupRestrictEquiv F).toMonoidHom (inertiaSubgroup F)) =>
          (c : AbsoluteGaloisGroup F → (C • B).TorsionCoeff m) h')
        (ContinuousMulEquiv.refl _ h)) :=
    funext fun h => hc' h
  rw [hfun]
  exact (ZInQ.Manuscript.RC.KummerMaps.compMem_B1_iff (ContinuousMulEquiv.refl _) (vcTors B C m)
    hI (fun h' : ↥(Subgroup.map (absoluteGaloisGroupRestrictEquiv F).toMonoidHom
      (inertiaSubgroup F)) => (c : AbsoluteGaloisGroup F → (C • B).TorsionCoeff m) h')).symm

end Unramified

section Adapter

open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem valuation_le_one_of_valued {a : v.adicCompletion K} (ha : Valued.v a ≤ 1) :
    valuation (v.adicCompletion K) a ≤ 1 := by
  have h : a ≤ᵥ 1 := (valued_le_iff_vle' v a 1).mp (by simpa using ha)
  rw [(valuation _).vle_iff_le, map_one] at h
  exact h

theorem valuation_eq_one_of_valued {a : v.adicCompletion K} (ha : Valued.v a = 1) :
    valuation (v.adicCompletion K) a = 1 := by
  refine le_antisymm (valuation_le_one_of_valued v ha.le) ?_
  have h : 1 ≤ᵥ a := (valued_le_iff_vle' v 1 a).mp (by simp [ha])
  rw [(valuation _).vle_iff_le, map_one] at h
  exact h

variable {F : Type} [Field F] [ValuativeRel F]

/-- Tau Ceti's integral model class from integral coefficients. PROVED. -/
theorem isIntegral_of_valuation_le (W : WeierstrassCurve F) (h1 : valuation F W.a₁ ≤ 1)
    (h2 : valuation F W.a₂ ≤ 1) (h3 : valuation F W.a₃ ≤ 1) (h4 : valuation F W.a₄ ≤ 1)
    (h6 : valuation F W.a₆ ≤ 1) : IsIntegral (valuation F).integer W :=
  ⟨⟨⟨⟨W.a₁, h1⟩, ⟨W.a₂, h2⟩, ⟨W.a₃, h3⟩, ⟨W.a₄, h4⟩, ⟨W.a₆, h6⟩⟩, by ext <;> rfl⟩⟩

/-- The integral model is elliptic when the discriminant is a unit. PROVED. -/
theorem isElliptic_integralModel_of_valuation_Δ (W : WeierstrassCurve F)
    [IsIntegral (valuation F).integer W] (hΔ : valuation F W.Δ = 1) :
    (integralModel (valuation F).integer W).IsElliptic := by
  have hb : ((integralModel (valuation F).integer W).baseChange F).Δ = W.Δ := by
    rw [baseChange_integralModel_eq]
  rw [WeierstrassCurve.baseChange, map_Δ] at hb
  exact ⟨(Valuation.integer.integers _).isUnit_iff_valuation_eq_one.mpr (by rw [hb]; exact hΔ)⟩

open scoped Classical in
/-- **The shared lemma for any `B/K_v` with good reduction in Disk's sense** (`GoodReductionV B`:
some change of variables has integral coefficients and unit discriminant), `v ∤ 2`, `m = 2^i`:
`κ(B(K_v)) = H¹_ur(K_v, B[m])`. PROVED from the counted prints, as `KumUr`. -/
theorem range_kummerMap_eq_unramifiedTorsionCohomology_of_goodReductionV
    (hPf : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneFiniteLocalDualityPrint)
    (hPL : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneLocalDualityPrint)
    (q28 : ZInQ.Contrib.OneProof.Ms7E24.MilneADT_I_2_8_p26) (h2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (B : WeierstrassCurve (v.adicCompletion K)) [B.IsElliptic]
    (hB : ZInQ.Contrib.OneProof.Ms2Calibration.Disk.GoodReductionV B) (i : ℕ) :
    (B.kummerMap (2 ^ i)
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)))).range =
      B.unramifiedTorsionCohomology (2 ^ i) := by
  obtain ⟨C, h1, h2', h3, h4, h6, hΔ⟩ := hB
  have : IsIntegral (valuation (v.adicCompletion K)).integer (C • B) :=
    isIntegral_of_valuation_le _ (valuation_le_one_of_valued v h1) (valuation_le_one_of_valued v h2')
      (valuation_le_one_of_valued v h3) (valuation_le_one_of_valued v h4)
      (valuation_le_one_of_valued v h6)
  have : (integralModel (valuation (v.adicCompletion K)).integer (C • B)).IsElliptic :=
    isElliptic_integralModel_of_valuation_Δ _ (valuation_eq_one_of_valued v hΔ)
  have : (C • B).IsElliptic := ZInQ.Contrib.GaloisPT.ShaBridge.isElliptic_of_good (C • B)
  have hK := range_kummerMap_eq_unramifiedTorsionCohomology v hPf hPL q28 h2 (C • B) i
  ext x
  constructor
  · rintro ⟨P, rfl⟩
    have hP : B.kummerMap (2 ^ i)
        (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero))) P =
        vcH1Equiv B C (2 ^ i) ((C • B).kummerMap (2 ^ i)
          (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)))
          ((Affine.Point.addEquivVariableChange B C).symm P)) := by
      rw [vcH1Equiv_kummerMap, AddEquiv.apply_symm_apply]
    rw [hP, vcH1Equiv_mem_unramified_iff, ← hK]
    exact ⟨_, rfl⟩
  · intro hx
    obtain ⟨y, rfl⟩ := (vcH1Equiv B C (2 ^ i)).surjective x
    rw [vcH1Equiv_mem_unramified_iff, ← hK] at hx
    obtain ⟨P, rfl⟩ := hx
    exact ⟨_, (vcH1Equiv_kummerMap B C _ _ P).symm⟩

end Adapter

end ZInQ.Contrib.LocalCoh
