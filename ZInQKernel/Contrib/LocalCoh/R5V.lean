import ZInQKernel.Contrib.LocalCoh.R5G

/-!
# R5 at a curve with good reduction in Disk's sense (lane C)

**`nonempty_quotKummer_equiv_kerSubQ_of_goodReductionV`** (PROVED): `nonempty_quotKummer_equiv_kerSubQ`
for any `B/K_v` with `Disk.GoodReductionV B`, by transport along the change of variables to a
model with good reduction (`GoodRedTransport`).
-/

noncomputable section

namespace ZInQ.Contrib.LocalCoh

open NumberField IsDedekindDomain TauCeti TauCeti.ContCohomology ValuativeRel WeierstrassCurve

section R5V

open scoped Classical

variable {F : Type} [Field F] (B : WeierstrassCurve F) (C : VariableChange F)

/-- The change of variables carries `ker(σ − q)` onto `ker(σ − q)`. -/
theorem map_vcTors_ker_subQ (m : ℕ) (τ : AbsoluteGaloisGroup F) (q : ℕ) :
    (subQ (sigmaT (C • B) m τ) q).ker.map (vcTors B C m).toAddMonoidHom =
      (subQ (sigmaT B m τ) q).ker := by
  ext t
  rw [AddSubgroup.mem_map_equiv, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, subQ_apply,
    subQ_apply]
  constructor
  · intro h
    have h' := congrArg (vcTors B C m) h
    rw [map_sub, map_nsmul, AddEquiv.apply_symm_apply, map_zero] at h'
    change vcTors B C m (τ • (vcTors B C m).symm t) - q • t = 0 at h'
    rwa [vcTors_smul, AddEquiv.apply_symm_apply] at h'
  · intro h
    apply (vcTors B C m).injective
    rw [map_sub, map_nsmul, AddEquiv.apply_symm_apply, map_zero]
    change vcTors B C m (τ • (vcTors B C m).symm t) - q • t = 0
    rwa [vcTors_smul, AddEquiv.apply_symm_apply]

end R5V

section R5VMain

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

open scoped Classical in
/-- **R5 at a curve with `GoodReductionV`.** PROVED. -/
theorem nonempty_quotKummer_equiv_kerSubQ_of_goodReductionV
    (hPf : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneFiniteLocalDualityPrint)
    (hPL : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneLocalDualityPrint)
    (q28 : ZInQ.Contrib.OneProof.Ms7E24.MilneADT_I_2_8_p26) (h2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (B : WeierstrassCurve (v.adicCompletion K)) [B.IsElliptic]
    (hB : ZInQ.Contrib.OneProof.Ms2Calibration.Disk.GoodReductionV B) (i : ℕ)
    {σ : Field.absoluteGaloisGroup (v.adicCompletion K)}
    (hσ : IsArithFrobeniusLift (v.adicCompletion K) σ) :
    Nonempty (H1 (AbsoluteGaloisGroup (v.adicCompletion K)) (B.TorsionCoeff (2 ^ i)) ⧸
        (B.kummerMap (2 ^ i)
          (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)))).range ≃+
      (subQ (sigmaT B (2 ^ i) (absoluteGaloisGroupRestrictEquiv (v.adicCompletion K) σ))
        (Nat.card (IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer))).ker) := by
  obtain ⟨C, h1, h2', h3, h4, h6, hΔ⟩ := hB
  have : IsIntegral (valuation (v.adicCompletion K)).integer (C • B) :=
    isIntegral_of_valuation_le _ (valuation_le_one_of_valued v h1)
      (valuation_le_one_of_valued v h2') (valuation_le_one_of_valued v h3)
      (valuation_le_one_of_valued v h4) (valuation_le_one_of_valued v h6)
  have : (integralModel (valuation (v.adicCompletion K)).integer (C • B)).IsElliptic :=
    isElliptic_integralModel_of_valuation_Δ _ (valuation_eq_one_of_valued v hΔ)
  have : (C • B).IsElliptic := ZInQ.Contrib.GaloisPT.ShaBridge.isElliptic_of_good (C • B)
  obtain ⟨Φ⟩ := nonempty_quotKummer_equiv_kerSubQ v hPf hPL q28 h2 (C • B) i hσ
  have hn : IsUnit (((2 ^ i : ℕ)) : v.adicCompletion K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero))
  have hmap : ((C • B).kummerMap (2 ^ i) hn).range.map (vcH1Equiv B C (2 ^ i)).toAddMonoidHom =
      (B.kummerMap (2 ^ i) hn).range := by
    ext x
    constructor
    · rintro ⟨y, ⟨P, rfl⟩, rfl⟩
      exact ⟨_, (vcH1Equiv_kummerMap B C (2 ^ i) hn P).symm⟩
    · rintro ⟨P, rfl⟩
      refine ⟨_, ⟨(Affine.Point.addEquivVariableChange B C).symm P, rfl⟩, ?_⟩
      change vcH1Equiv B C (2 ^ i) _ = _
      rw [vcH1Equiv_kummerMap, AddEquiv.apply_symm_apply]
  let eQ := QuotientAddGroup.congr _ _ (vcH1Equiv B C (2 ^ i)) hmap
  let eK := ((vcTors B C (2 ^ i)).addSubgroupMap _).trans (AddEquiv.addSubgroupCongr
    (map_vcTors_ker_subQ B C (2 ^ i) (absoluteGaloisGroupRestrictEquiv (v.adicCompletion K) σ)
      (Nat.card (IsLocalRing.ResidueField ↥(valuation (v.adicCompletion K)).integer))))
  exact ⟨eQ.symm.trans (Φ.trans eK)⟩

end R5VMain

end ZInQ.Contrib.LocalCoh
