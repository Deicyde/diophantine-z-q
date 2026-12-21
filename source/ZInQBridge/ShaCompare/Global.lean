import ZInQKernel.Contrib.OneProof.SelmerTwoPower
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import OAI.NumberTheory.ShaFiniteness.Statement

/-!
# Comparing two Tate–Shafarevich groups: the global comparison map

`Φ0 E : H¹(G_ℚ, E(ℚˢ)) → H¹(Gal(Qbar/ℚ), E(Qbar))` from Tau Ceti's continuous cohomology
(separable closure, `ForcedDiscrete` coefficients) to the cohomology group of openai/math
(`OAI.NumberTheory.ShaFiniteness.Galois.H1`), induced by an isomorphism `φ : ℚˢ ≃ₐ[ℚ] Qbar`.
It is injective.
-/

noncomputable section

namespace ZInQ.Bridge.ShaCompare

open TauCeti TauCeti.ContCohomology WeierstrassCurve WeierstrassCurve.Affine
open OAI.NumberTheory.ShaFiniteness
open scoped Classical Topology

instance : IsAlgClosure ℚ (SeparableClosure ℚ) := ⟨inferInstance, inferInstance⟩

/-- An isomorphism between the two algebraic closures of `ℚ` in play. -/
def φ : SeparableClosure ℚ ≃ₐ[ℚ] Qbar := IsAlgClosure.equiv ℚ _ _

/-- Conjugation by `φ`, from OpenAI's Galois group to Tau Ceti's. -/
def conj : Gal(Qbar/ℚ) ≃* AbsoluteGaloisGroup ℚ := (AlgEquiv.autCongr φ).symm

lemma conj_apply (σ : Gal(Qbar/ℚ)) (x : SeparableClosure ℚ) :
    conj σ x = φ.symm (σ (φ x)) := rfl

lemma φ_conj (σ : Gal(Qbar/ℚ)) (x : SeparableClosure ℚ) : φ (conj σ x) = σ (φ x) := by
  rw [conj_apply, AlgEquiv.apply_symm_apply]

lemma continuous_conj : Continuous conj := by
  refine continuous_of_continuousAt_one conj.toMonoidHom ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨L, hfin, h⟩ := (krullTopology_mem_nhds_one_iff ..).1 hs
  let b := Module.finBasis ℚ L
  have hb : ∀ᶠ σ : Gal(Qbar/ℚ) in 𝓝 1, ∀ j, σ (φ (b j)) = φ (b j) :=
    Filter.eventually_all.2 fun _ => Galois.fixes_eventually ℚ Qbar _
  change ∀ᶠ σ in 𝓝 1, conj σ ∈ s
  filter_upwards [hb] with σ hσ
  have eq : ((conj σ).toAlgHom.comp L.val).toLinearMap = L.val.toLinearMap :=
    b.ext fun j => φ.injective ((φ_conj σ (b j)).trans (hσ j))
  exact h ((L.mem_fixingSubgroup_iff _).2 fun x hx => DFunLike.congr_fun eq ⟨x, hx⟩)

variable (E : WeierstrassCurve ℚ)

/-- The map on points induced by `φ`. -/
def T0 : (E⁄(SeparableClosure ℚ)).toAffine.Point →+ Galois.Points E Qbar :=
  Point.map (W' := E.toAffine) φ.toAlgHom

/-- The map on points induced by `φ⁻¹`. -/
def T0inv : Galois.Points E Qbar →+ (E⁄(SeparableClosure ℚ)).toAffine.Point :=
  Point.map (W' := E.toAffine) φ.symm.toAlgHom

lemma T0_T0inv (P : Galois.Points E Qbar) : T0 E (T0inv E P) = P := by
  cases P with
  | zero => rfl
  | some x y h => exact (Point.some.injEq ..).mpr ⟨φ.apply_symm_apply x, φ.apply_symm_apply y⟩

lemma T0_injective : Function.Injective (T0 E) := Point.map_injective _

lemma T0_map_conj (σ : Gal(Qbar/ℚ)) (X : (E⁄(SeparableClosure ℚ)).toAffine.Point) :
    T0 E (Point.map (W' := E.toAffine) (conj σ).toAlgHom X) = Galois.act E σ (T0 E X) := by
  cases X with
  | zero => rfl
  | some x y h => exact (Point.some.injEq ..).mpr ⟨φ_conj σ x, φ_conj σ y⟩

/-- The comparison map on cocycles. -/
def Ψ : Z1 (AbsoluteGaloisGroup ℚ) E.PointCoeff →+ Galois.cocycles E ℚ Qbar where
  toFun z := ⟨fun σ =>
      T0 E (E.pointCoeffEquiv.symm ((z : AbsoluteGaloisGroup ℚ → E.PointCoeff) (conj σ))),
    ((IsLocallyConstant.iff_continuous _).2 ((mem_Z1_iff.1 z.2).1.comp continuous_conj)).comp
      (fun P => T0 E (E.pointCoeffEquiv.symm P)),
    fun σ τ => by
      beta_reduce
      rw [map_mul, (mem_Z1_iff.1 z.2).2, map_add, map_add, pointCoeffEquiv_symm_smul, T0_map_conj,
        add_comm]⟩
  map_zero' := Subtype.ext (funext fun σ => by
    change T0 E (E.pointCoeffEquiv.symm 0) = 0
    rw [map_zero, map_zero])
  map_add' z w := Subtype.ext (funext fun σ => by
    change T0 E (E.pointCoeffEquiv.symm (_ + _)) = T0 E _ + T0 E _
    rw [map_add, map_add])

lemma Ψ_apply (z : Z1 (AbsoluteGaloisGroup ℚ) E.PointCoeff) (σ : Gal(Qbar/ℚ)) :
    (Ψ E z).1 σ =
      T0 E (E.pointCoeffEquiv.symm ((z : AbsoluteGaloisGroup ℚ → E.PointCoeff) (conj σ))) := rfl

lemma Ψ_mem_range_iff (z : Z1 (AbsoluteGaloisGroup ℚ) E.PointCoeff) :
    Ψ E z ∈ (Galois.coboundary E ℚ Qbar).range ↔
      (z : AbsoluteGaloisGroup ℚ → E.PointCoeff) ∈ B1 (AbsoluteGaloisGroup ℚ) E.PointCoeff := by
  rw [mem_B1_iff]
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨E.pointCoeffEquiv (T0inv E P), fun g => ?_⟩
    apply E.pointCoeffEquiv.symm.injective
    apply T0_injective E
    obtain ⟨σ, rfl⟩ := conj.surjective g
    have h := congrFun (congrArg Subtype.val hP) σ
    rw [Ψ_apply] at h
    rw [← h, map_sub, map_sub, pointCoeffEquiv_symm_smul, AddEquiv.symm_apply_apply, T0_map_conj,
      T0_T0inv]
    rfl
  · rintro ⟨m, hm⟩
    refine ⟨T0 E (E.pointCoeffEquiv.symm m), Subtype.ext (funext fun σ => ?_)⟩
    change Galois.act E σ (T0 E (E.pointCoeffEquiv.symm m)) - T0 E (E.pointCoeffEquiv.symm m) = _
    rw [Ψ_apply, ← hm (conj σ), map_sub, map_sub, pointCoeffEquiv_symm_smul, T0_map_conj]

/-- The comparison map on `H¹`. -/
def Φ0 : H1 (AbsoluteGaloisGroup ℚ) E.PointCoeff →+ Galois.H1 E ℚ Qbar :=
  QuotientAddGroup.map _ _ (Ψ E)
    (fun z hz => (Ψ_mem_range_iff E z).2 (AddSubgroup.mem_addSubgroupOf.1 hz))

lemma Φ0_mk (z : Z1 (AbsoluteGaloisGroup ℚ) E.PointCoeff) :
    Φ0 E (H1pi _ _ z) = QuotientAddGroup.mk (Ψ E z) := rfl

lemma Φ0_injective : Function.Injective (Φ0 E) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    have hx' : Ψ E z ∈ (Galois.coboundary E ℚ Qbar).range :=
      (QuotientAddGroup.eq_zero_iff _).1 hx
    exact (QuotientAddGroup.eq_zero_iff _).2
      (AddSubgroup.mem_addSubgroupOf.2 ((Ψ_mem_range_iff E z).1 hx'))

end ZInQ.Bridge.ShaCompare
