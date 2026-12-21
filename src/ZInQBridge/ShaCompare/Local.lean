import ZInQBridge.ShaCompare.Global

/-!
# Comparing two Tate–Shafarevich groups: the local condition

For a characteristic-zero field `K` (a completion of `ℚ`), a class of Tau Ceti's
`H¹(G_ℚ, E(ℚˢ))` that restricts to zero in `H¹(G_K, E(Kˢ))` along some embedding `ℚˢ → Kˢ` is sent by
the comparison map `Φ0` to a class that OpenAI's restriction map `Galois.res E K (embedding K)` kills.
-/

noncomputable section

namespace ZInQ.Bridge.ShaCompare

open TauCeti TauCeti.ContCohomology WeierstrassCurve WeierstrassCurve.Affine
open OAI.NumberTheory.ShaFiniteness
open scoped Classical Topology

/-- The type of embeddings of separable closures, elaborated over general fields so that it carries
the algebra structures Tau Ceti expects. -/
abbrev SepEmb (K L : Type*) [Field K] [Field L] [Algebra K L] :=
  SeparableClosure K →ₐ[K] SeparableClosure L

section Independence

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L] (W : WeierstrassCurve K)

/-- Vanishing of the restriction along one embedding gives an explicit coboundary along any other
embedding (independence of the embedding, proved directly). -/
lemma exists_coboundary (τ τ' : SeparableClosure K →ₐ[K] SeparableClosure L)
    (z : Z1 (AbsoluteGaloisGroup K) W.PointCoeff)
    (h : W.pointRes τ (z : H1 (AbsoluteGaloisGroup K) W.PointCoeff) = 0) :
    ∃ Q : (W.baseChange L).PointCoeff, ∀ g : AbsoluteGaloisGroup L,
      g • Q - Q = W.pointCoeffBaseChange τ'
        ((z : AbsoluteGaloisGroup K → W.PointCoeff) (absoluteGaloisGroupMap τ' g)) := by
  obtain ⟨h0, rfl⟩ := τ.exists_comp_eq_of_normal τ'
  rw [pointRes_eq_explicitMap1, explicitMap1_mk, H1pi_eq_zero_iff, mem_B1_iff] at h
  obtain ⟨Q, hQ⟩ := h
  simp only [cocyclesMap1_apply] at hQ
  have hc := (mem_Z1_iff.1 z.2).2
  refine ⟨Q + W.pointCoeffBaseChange τ ((z : AbsoluteGaloisGroup K → W.PointCoeff) h0), fun g => ?_⟩
  have e1 : h0 • (z : AbsoluteGaloisGroup K → W.PointCoeff)
        (h0⁻¹ * absoluteGaloisGroupMap τ g * h0) =
      absoluteGaloisGroupMap τ g • (z : AbsoluteGaloisGroup K → W.PointCoeff) h0 +
        (z : AbsoluteGaloisGroup K → W.PointCoeff) (absoluteGaloisGroupMap τ g) -
        (z : AbsoluteGaloisGroup K → W.PointCoeff) h0 := by
    have h1 := hc h0 (h0⁻¹ * absoluteGaloisGroupMap τ g * h0)
    have h2 := hc (absoluteGaloisGroupMap τ g) h0
    rw [show h0 * (h0⁻¹ * absoluteGaloisGroupMap τ g * h0) = absoluteGaloisGroupMap τ g * h0 by
      group] at h1
    rw [eq_sub_iff_add_eq, ← h1, h2]
  have e2 : absoluteGaloisGroupMap (τ.comp ↑h0) g = h0⁻¹ * absoluteGaloisGroupMap τ g * h0 :=
    absoluteGaloisGroupMap_comp τ h0 g
  have e3 := W.pointCoeffBaseChange_comp τ h0
    ((z : AbsoluteGaloisGroup K → W.PointCoeff) (h0⁻¹ * absoluteGaloisGroupMap τ g * h0))
  rw [e2]
  refine Eq.trans ?_ e3.symm
  rw [e1, map_sub, map_add, pointCoeffBaseChange_smul, ← hQ g, smul_add]
  abel

end Independence

variable (E : WeierstrassCurve ℚ) (K : Type) [Field K] [CharZero K] [Algebra ℚ K]

instance : IsAlgClosure K (SeparableClosure K) :=
  haveI : CharZero (SeparableClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective
  ⟨inferInstance, inferInstance⟩

/-- An isomorphism between the two algebraic closures of `K` in play. -/
def ψ : SeparableClosure K ≃ₐ[K] AlgebraicClosure K := IsAlgClosure.equiv K _ _

/-- The algebra structure on a separable closure that Tau Ceti's groups expect. -/
@[reducible] def genAlg (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Algebra K (SeparableClosure L) := inferInstance

/-- OpenAI's embedding `Qbar → AlgebraicClosure K`, transported to separable closures. -/
def τ' : SepEmb ℚ K :=
  letI : Algebra ℚ (SeparableClosure K) := genAlg ℚ K
  RingHom.toRatAlgHom ((ψ K).symm.toRingEquiv.toRingHom.comp
    ((Galois.embedding K).toRingHom.comp φ.toRingEquiv.toRingHom))

lemma ψ_τ' (x : SeparableClosure ℚ) : ψ K (τ' K x) = Galois.embedding K (φ x) :=
  (ψ K).apply_symm_apply _

/-- Conjugation by `ψ`. -/
def conjK : Gal(AlgebraicClosure K/K) ≃* AbsoluteGaloisGroup K := (AlgEquiv.autCongr (ψ K)).symm

omit [Algebra ℚ K] in
lemma ψ_conjK (σ : Gal(AlgebraicClosure K/K)) (x : SeparableClosure K) :
    ψ K (conjK K σ x) = σ (ψ K x) :=
  (ψ K).apply_symm_apply _

lemma curve_eq {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra A B] [Algebra ℚ B] :
    (E.baseChange A).baseChange B = E.baseChange B := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1
  exact Subsingleton.elim _ _

/-- The map on points induced by `ψ`, from Tau Ceti's local points to OpenAI's. -/
def T : ((E.baseChange K).baseChange (SeparableClosure K)).toAffine.Point →+
    Galois.Points E (AlgebraicClosure K) :=
  AddMonoidHom.comp
    (AddEquiv.cast (M := fun V : WeierstrassCurve (AlgebraicClosure K) => V.toAffine.Point)
      (curve_eq E)).toAddMonoidHom
    (Point.map (W' := (E.baseChange K).toAffine) (ψ K).toAlgHom)

lemma T_some {x y : SeparableClosure K}
    (h : ((E.baseChange K).baseChange (SeparableClosure K)).toAffine.Nonsingular x y) :
    ∃ h', T E K (.some x y h) = .some (ψ K x) (ψ K y) h' := by
  have hns := ((E.baseChange K).toAffine.baseChange_nonsingular (ψ K).toAlgHom.injective x y).mpr h
  exact ⟨_, Point.cast_some (curve_eq E) hns⟩

lemma T_map (σ : Gal(AlgebraicClosure K/K))
    (X : ((E.baseChange K).baseChange (SeparableClosure K)).toAffine.Point) :
    T E K (Point.map (W' := (E.baseChange K).toAffine) (conjK K σ).toAlgHom X) =
      Galois.act E σ (T E K X) := by
  rcases X with _ | ⟨x, y, h⟩
  · change T E K 0 = Galois.act E σ (T E K 0)
    rw [map_zero, map_zero]
  · obtain ⟨h1, e1⟩ := T_some E K h
    obtain ⟨h2, e2⟩ := T_some E K
      (((E.baseChange K).toAffine.baseChange_nonsingular (conjK K σ).toAlgHom.injective x y).mpr h)
    rw [Point.map_some, e2, e1]
    exact (Point.some.injEq ..).mpr ⟨ψ_conjK K σ x, ψ_conjK K σ y⟩

lemma T_pointCoeffBaseChange (X : E.PointCoeff) :
    T E K ((E.baseChange K).pointCoeffEquiv.symm (E.pointCoeffBaseChange (τ' K) X)) =
      Galois.incl E (Galois.embedding K) (T0 E (E.pointCoeffEquiv.symm X)) := by
  obtain ⟨P, rfl⟩ := E.pointCoeffEquiv.surjective X
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def]
    simp only [map_zero]
  · rw [AddEquiv.symm_apply_apply, pointCoeffBaseChange_pointCoeffEquiv_some,
      AddEquiv.symm_apply_apply]
    obtain ⟨h1, e1⟩ := T_some E K (E.nonsingular_baseChange_separableClosure (τ' K) h)
    rw [e1]
    exact (Point.some.injEq ..).mpr ⟨ψ_τ' K x, ψ_τ' K y⟩

/-- **The local condition transfers.** -/
theorem res_Φ0_eq_zero (τ : SepEmb ℚ K) (z : Z1 (AbsoluteGaloisGroup ℚ) E.PointCoeff)
    (h : E.pointRes τ (z : H1 (AbsoluteGaloisGroup ℚ) E.PointCoeff) = 0) :
    Galois.res E K (Galois.embedding K)
      (Φ0 E (z : H1 (AbsoluteGaloisGroup ℚ) E.PointCoeff)) = 0 := by
  obtain ⟨Q, hQ⟩ := exists_coboundary E τ (τ' K) z h
  change (QuotientAddGroup.mk (Galois.resZ E K (Galois.embedding K) (Ψ E z)) :
    Galois.H1 E K (AlgebraicClosure K)) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨T E K ((E.baseChange K).pointCoeffEquiv.symm Q), Subtype.ext (funext fun σ => ?_)⟩
  change Galois.act E σ (T E K ((E.baseChange K).pointCoeffEquiv.symm Q)) -
      T E K ((E.baseChange K).pointCoeffEquiv.symm Q) =
    Galois.incl E (Galois.embedding K) (T0 E (E.pointCoeffEquiv.symm
      ((z : AbsoluteGaloisGroup ℚ → E.PointCoeff)
        (conj (Galois.resG K (Galois.embedding K) σ)))))
  have hg : absoluteGaloisGroupMap (τ' K) (conjK K σ) =
      conj (Galois.resG K (Galois.embedding K) σ) :=
    (absoluteGaloisGroupMap_eq_iff _).2 fun x => (ψ K).injective <| by
      rw [ψ_conjK, ψ_τ', ψ_τ', φ_conj, Galois.resG_spec]
  rw [← hg, ← T_pointCoeffBaseChange, ← hQ (conjK K σ), map_sub, map_sub,
    pointCoeffEquiv_symm_smul, T_map]

end ZInQ.Bridge.ShaCompare
