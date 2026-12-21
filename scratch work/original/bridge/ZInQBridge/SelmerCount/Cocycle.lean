import ZInQKernel.Contrib.OneProof.SelmerTwoPower
import ZInQBridge.Counting

/-!
# Cocycle computations comparing `Sel_{2^n}(E/ℚ)` with `Sel_{2^∞}(E/ℚ)[2^n]`
-/

noncomputable section

namespace ZInQ.Bridge

open ZInQ.Manuscript.SelmerTwoPower TauCeti TauCeti.ContCohomology

variable (E : WeierstrassCurve ℚ)

local notation "G" => AbsoluteGaloisGroup ℚ

/-- `2^n` is invertible in `ℚ`. -/
theorem isUnit_two_pow (n : ℕ) : IsUnit (((2 ^ n : ℕ)) : ℚ) :=
  isUnit_iff_ne_zero.2 (by positivity)

/-- The map `H¹(G_ℚ, E[2^n]) → H¹(G_ℚ, E[2^∞])`. -/
abbrev jH (n : ℕ) : H1 G (E.TorsionCoeff (2 ^ n)) →+ H1 G (TwoPowerCoeff E) :=
  explicitCoeff1 G (E.TorsionCoeff (2 ^ n)) (torsionToTwoPower E n) continuous_of_discreteTopology

/-- A class of `H¹(G_ℚ, E[2^n])` is Selmer exactly when its image in `H¹(G_ℚ, E[2^∞])` is. -/
theorem mem_selmerAt_iff (n : ℕ) (c : H1 G (E.TorsionCoeff (2 ^ n))) :
    c ∈ selmerAt E n ↔ jH E n c ∈ selmerTwoPower E := by
  have hcomp : explicitCoeff1 G (TwoPowerCoeff E) (twoPowerCoeffIncl E)
      continuous_of_discreteTopology (jH E n c) =
      explicitCoeff1 G (E.TorsionCoeff (2 ^ n)) (E.torsionCoeffIncl (2 ^ n))
        continuous_of_discreteTopology c := by
    rw [← twoPowerCoeffIncl_comp_torsionToTwoPower, explicitCoeff1_comp]
    rfl
  rw [selmerTwoPower, AddSubgroup.mem_comap, hcomp, sha, selmerAt, AddSubgroup.mem_inf,
    AddSubgroup.mem_inf, WeierstrassCurve.mem_selmerGroup_iff,
    WeierstrassCurve.mem_selmerGroup_iff]

variable [E.IsElliptic]

/-- `E(ℚˢ)` is divisible by `2^n`. -/
theorem exists_nsmul_eq (n : ℕ) (P : E.PointCoeff) : ∃ Q : E.PointCoeff, 2 ^ n • Q = P := by
  obtain ⟨Q, hQ⟩ := (E.kummerShortExact (2 ^ n) (isUnit_two_pow n)).proj_surjective P
  rw [WeierstrassCurve.kummerShortExact_proj, nsmulAddMonoidHom_apply] at hQ
  exact ⟨Q, hQ⟩

/-- **Every class of `H¹(G_ℚ, E[2^∞])` killed by `2^n` comes from `H¹(G_ℚ, E[2^n])`.** -/
theorem exists_jH_eq_of_nsmul_eq_zero (n : ℕ) (c : H1 G (TwoPowerCoeff E))
    (h2 : 2 ^ n • c = 0) : ∃ c', jH E n c' = c := by
  induction c using QuotientAddGroup.induction_on with
  | _ f =>
  rw [← QuotientAddGroup.mk_nsmul, H1pi_eq_zero_iff, mem_B1_iff] at h2
  obtain ⟨P0, hP0⟩ := h2
  obtain ⟨Q0, hQ0⟩ := exists_nsmul_eq E n (P0 : E.PointCoeff)
  have hQmem : Q0 ∈ AddCommGroup.primaryComponent E.PointCoeff 2 := by
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp P0.2
    exact AddCommGroup.mem_primaryComponent.mpr ⟨k + n, by rw [pow_add, mul_smul, hQ0, hk]⟩
  let Q : TwoPowerCoeff E := ⟨Q0, hQmem⟩
  have he : ((f : G → TwoPowerCoeff E) - d0 G (TwoPowerCoeff E) Q) ∈ Z1 G (TwoPowerCoeff E) :=
    sub_mem f.2 (B1_le_Z1 _ _ (d0_mem_B1 Q))
  have hval : ∀ σ : G, 2 ^ n • ((((f : G → TwoPowerCoeff E) σ -
      d0 G (TwoPowerCoeff E) Q σ : TwoPowerCoeff E)) : E.PointCoeff) = 0 := by
    intro σ
    have key := congrArg Subtype.val (hP0 σ)
    simp only [AddSubgroup.coe_sub, coe_smul_twoPowerCoeff, AddSubgroup.coe_nsmul,
      Pi.smul_apply] at key
    rw [d0_apply, AddSubgroup.coe_sub, AddSubgroup.coe_sub, coe_smul_twoPowerCoeff, nsmul_sub,
      nsmul_sub, smul_comm (2 ^ n) σ Q0, hQ0, key, sub_self]
  let a : G → E.TorsionCoeff (2 ^ n) := fun σ =>
    ⟨(((f : G → TwoPowerCoeff E) σ - d0 G (TwoPowerCoeff E) Q σ : TwoPowerCoeff E) :
      E.PointCoeff), AddSubgroup.torsionBy.nsmul_iff.2 (hval σ)⟩
  have hae : ∀ σ : G, ((torsionToTwoPower E n : E.TorsionCoeff (2 ^ n) →+[G] TwoPowerCoeff E) :
        E.TorsionCoeff (2 ^ n) →+ TwoPowerCoeff E) (a σ) =
      ((f : G → TwoPowerCoeff E) - d0 G (TwoPowerCoeff E) Q) σ := fun σ => Subtype.ext rfl
  have ha : a ∈ Z1 G (E.TorsionCoeff (2 ^ n)) :=
    mem_Z1_of_injective_comp_mem_Z1
      (φ := ((torsionToTwoPower E n : E.TorsionCoeff (2 ^ n) →+[G] TwoPowerCoeff E) :
        E.TorsionCoeff (2 ^ n) →+ TwoPowerCoeff E))
      (fun x y hxy => Subtype.ext
        (congrArg (fun z : TwoPowerCoeff E => (z : E.PointCoeff)) hxy))
      (fun g x => (torsionToTwoPower E n).map_smul g x) hae he
  refine ⟨((⟨a, ha⟩ : Z1 G (E.TorsionCoeff (2 ^ n))) : H1 G (E.TorsionCoeff (2 ^ n))), ?_⟩
  rw [explicitCoeff1_mk, H1pi_eq_iff, mem_B1_iff]
  refine ⟨-Q, fun σ => ?_⟩
  rw [Pi.sub_apply]
  refine (?_ : _ = ((f : G → TwoPowerCoeff E) - d0 G (TwoPowerCoeff E) Q) σ -
    (f : G → TwoPowerCoeff E) σ).trans
    (congrArg (fun z => z - (f : G → TwoPowerCoeff E) σ)
      ((cocyclesMap1_apply _ _ _ _ _ _ _ _ _ σ).trans (hae σ)).symm)
  rw [Pi.sub_apply, d0_apply, smul_neg]
  abel

/-- The surjectivity half of `Sel_{2^n} → Sel_{2^∞}[2^n]`. -/
theorem exists_selmerAt_of_nsmul_eq_zero (n : ℕ) (c : H1 G (TwoPowerCoeff E))
    (hc : c ∈ selmerTwoPower E) (h2 : 2 ^ n • c = 0) :
    ∃ c' ∈ selmerAt E n, jH E n c' = c := by
  obtain ⟨c', rfl⟩ := exists_jH_eq_of_nsmul_eq_zero E n c h2
  exact ⟨c', (mem_selmerAt_iff E n c').2 hc, rfl⟩

/-- **The kernel of `H¹(G_ℚ, E[2^n]) → H¹(G_ℚ, E[2^∞])` consists of Kummer classes of `2`-power
torsion points of `E(ℚ)`.** -/
theorem exists_kummerMap_eq_of_jH_eq_zero (n : ℕ) (c : H1 G (E.TorsionCoeff (2 ^ n)))
    (h : jH E n c = 0) :
    ∃ R : E.toAffine.Point, (∃ k : ℕ, 2 ^ k • R = 0) ∧
      E.kummerMap (2 ^ n) (isUnit_two_pow n) R = c := by
  induction c using QuotientAddGroup.induction_on with
  | _ f =>
  rw [explicitCoeff1_mk, H1pi_eq_zero_iff, mem_B1_iff] at h
  obtain ⟨Q, hQ⟩ := h
  have hQ' : ∀ σ : G, σ • (Q : E.PointCoeff) - Q = ((f : G → E.TorsionCoeff (2 ^ n)) σ :
      E.PointCoeff) := by
    intro σ
    have key := (hQ σ).trans (cocyclesMap1_apply _ _ _ _ _ _ _ _ f σ)
    simp only [ContinuousMonoidHom.coe_id, id_eq] at key
    have key' := congrArg Subtype.val key
    simp only [AddSubgroup.coe_sub, coe_smul_twoPowerCoeff] at key'
    exact key'
  have hfix : ∀ σ : G, σ • (2 ^ n • (Q : E.PointCoeff)) = 2 ^ n • (Q : E.PointCoeff) := by
    intro σ
    have h0 : 2 ^ n • ((f : G → E.TorsionCoeff (2 ^ n)) σ : E.PointCoeff) = 0 :=
      AddSubgroup.torsionBy.nsmul_iff.1 ((f : G → E.TorsionCoeff (2 ^ n)) σ).2
    rw [← hQ' σ, nsmul_sub, sub_eq_zero, smul_comm] at h0
    exact h0
  obtain ⟨R, hR⟩ := E.mem_H0_pointCoeff_iff.1
    ((FixedPoints.mem_addSubgroup _ _ _).2 hfix)
  refine ⟨R, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp Q.2
    refine ⟨k, E.basePointCoeff_injective ?_⟩
    rw [map_nsmul, hR, smul_comm, hk, smul_zero, map_zero]
  · rw [WeierstrassCurve.kummerMap_eq_H1pi (isUnit_two_pow n) hR.symm]
    exact congrArg (fun z : Z1 G (E.TorsionCoeff (2 ^ n)) => (z : H1 G (E.TorsionCoeff (2 ^ n))))
      (Subtype.ext (funext fun σ => Subtype.ext (hQ' σ)))

end ZInQ.Bridge
