import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SmIotaB

/-!
# si · `sm_ι_factor`: bijectivity and bound of the components of `b′`

* `bL_bijective` (PROVED): `b′_L` is bijective in every degree;
* `bU_gLamQI` (PROVED): `b′_U` has bound `μ_c = ∏_j μ_j` (D4 at the places of the chain; D3 and
  the vanishing outside degrees `0, 1` at the old places of `S`; bijective elsewhere).

Kinds: PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (Lev TateS projLev levTop continuousSMul_lev)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerCondition)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (idGHom)
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 Rz bcCx bcHom)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (oldCondMap KummerPkInput ChainInput fib0_algebraMap fib0_t
  famCond piProj)
open ZInQ.Contrib.OneProof.Ms3StageInverseChain (chainMu)
open scoped PowerSeries.WithPiTopology

attribute [local instance] levTop continuousSMul_lev
  ZInQ.Contrib.OneProof.Ms3StageInverseChain.fibAlg

/-! ### Vanishing outside degrees `0` and `1` -/

section Sub

/-- A condition complex of cocycles vanishes outside the degrees `0` and `1`. PROVED. -/
theorem cocycleCondition_subsingleton {k : Type} [CommRing k] {G : Type} [Group G]
    [TopologicalSpace G] [ContinuousMul G] {M : Type} [AddCommGroup M] [Module k M]
    [DistribMulAction G M] [SMulCommClass G k M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul k M] [ContinuousSMul G M] (Z : Submodule k (contCochain k G M 1))
    (hZ : ∀ z ∈ Z, contD k G M 1 z = 0) (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    Subsingleton ((cocycleCondition Z hZ).X i) := by
  rcases i with (_ | _ | m) | m
  · exact absurd rfl h0
  · exact absurd rfl h1
  · show Subsingleton ↥(⊥ : Submodule k (contCochain k G M (m + 2)))
    infer_instance
  · show Subsingleton PUnit
    infer_instance

/-- The base change of a vanishing module vanishes. PROVED. -/
theorem bc_subsingleton {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (X : GCx A) (i : ℤ)
    [Subsingleton (X.X i)] : Subsingleton ((bcCx B X).X i) :=
  ⟨fun a b => (ZInQ.Contrib.OneProof.Ms3StageInverseChain.tensor_eq_zero_of_subsingleton a).trans
    (ZInQ.Contrib.OneProof.Ms3StageInverseChain.tensor_eq_zero_of_subsingleton b).symm⟩

/-- A map between vanishing modules is bijective. PROVED. -/
theorem bijective_of_subsingleton {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Subsingleton M] [Subsingleton N] (f : M →ₗ[R] N) :
    Function.Bijective f :=
  ⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

variable {K : Type} [Field K] [NumberField K] {S' : Set (HeightOneSpectrum (𝓞 K))}
  {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (GKS K S') M] [SMulCommClass (GKS K S') k M] [TopologicalSpace M]
  [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul (GKS K S') M] {w : Places K S'}

/-- The base change of a transport of conditions is bijective. PROVED. -/
theorem bcHom_condCast_bijective (B : Type) [CommRing B] [Algebra k B] {c c' : CondAt K S' k M w}
    (h : c = c') (n : ℤ) : Function.Bijective ((bcHom B (condCast h)).f n n rfl) := by
  subst h
  have e : ∀ z, (bcHom B (condCast (rfl : c = c))).f n n rfl z = z := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul b u => exact LinearMap.baseChange_tmul _ _ _
    | add x y hx hy =>
      exact ((bcHom B (condCast (rfl : c = c))).f n n rfl).map_add x y |>.trans
        (congrArg₂ (· + ·) hx hy)
  exact ⟨fun a b hab => by rwa [e, e] at hab, fun b => ⟨b, e b⟩⟩

end Sub

/-! ### The stage -/

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)
  (hh : Fam.h x = 1) (hSs : S ⊆ P.S (n + 1))

open scoped Classical in
/-- The Kummer condition vanishes outside the degrees `0` and `1`. PROVED. -/
theorem tateKummer_subsingleton (v : HeightOneSpectrum (𝓞 C.K)) (i : ℤ) (h0 : i ≠ 0)
    (h1 : i ≠ 1) :
    Subsingleton ((tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull v).X i) :=
  cocycleCondition_subsingleton _ _ i h0 h1

open scoped Classical in
/-- The stage condition above `2N` vanishes outside the degrees `0` and `1`. PROVED. -/
theorem famCond_subsingleton (v₀ : Places C.K (P.S₀ (n + 1))) (hv : v₀.1 ∈ P.Pk) (i : ℤ)
    (h0 : i ≠ 0) (h1 : i ≠ 1) : Subsingleton ((famCond P n v₀).U.X i) := by
  unfold ZInQ.Contrib.OneProof.Ms7Mx.E4.famCond ZInQ.Contrib.CloudB3E2.NormCochain.condK
  split
  · exact cocycleCondition_subsingleton _ _ i h0 h1
  · contradiction

variable (hkum : KummerPkInput P hFull n)

open scoped Classical in
/-- **D3 in every degree**: at an old place above `2N` the base-changed stage map of conditions
is bijective. PROVED. -/
theorem oldCond_bc_bijective (v₀ : Places C.K (P.S₀ (n + 1))) (hv : v₀.1 ∈ P.Pk) (i : ℤ) :
    Function.Bijective (((oldCondMap P hFull n hh hSs hkum v₀).F.bc (fib0_algebraMap (n + 1))
      (fib0_t (n + 1))).f i i rfl) := by
  by_cases h0 : i = 0
  · subst h0
    exact oldCondMap_bc_zero_bijective P hFull n hh hSs hkum v₀ hv
  by_cases h1 : i = 1
  · subst h1
    exact oldCondMap_bc_one_bijective P hFull n hh hSs hkum v₀ hv
  have := tateKummer_subsingleton hFull v₀.1 i h0 h1
  have := famCond_subsingleton P n v₀ hv i h0 h1
  have := bc_subsingleton (B := Rz (n + 1))
    (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull v₀.1) i
  have := bc_subsingleton (B := Rz (n + 1)) (famCond P n v₀).U i
  exact bijective_of_subsingleton _

variable (hpl : ∀ j, P.pl j ∈ S)

omit [(Ecurve ℓ).IsElliptic] in
open scoped Classical in
theorem srcIdx_inl_pos (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∈ S) :
    srcIdx P n hpl (.inl v₀) = .inl ⟨v₀.1, h⟩ := by
  simp only [srcIdx, h, ↓reduceDIte]

omit [(Ecurve ℓ).IsElliptic] in
open scoped Classical in
theorem srcIdx_inl_neg (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∉ S) :
    srcIdx P n hpl (.inl v₀) = .inr ⟨v₀.1, P.hS (n + 1) v₀.2, h⟩ := by
  simp only [srcIdx, h, ↓reduceDIte]

open scoped Classical in
theorem bLw_inl_pos (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∈ S) (i : ℤ)
    (z : (piCx (Sum.elim (AL P n hSs) (BL P n hSs))).X i) :
    (bLw P hFull n hh hSs hpl (.inl v₀)).f i i rfl z =
      (bLoc P hFull n hh hSs v₀.1).f i i rfl (z (.inl ⟨v₀.1, h⟩)) := by
  simp only [bLw, h, ↓reduceDIte]
  rfl

open scoped Classical in
theorem bLw_inl_neg (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∉ S) (i : ℤ)
    (z : (piCx (Sum.elim (AL P n hSs) (BL P n hSs))).X i) :
    (bLw P hFull n hh hSs hpl (.inl v₀)).f i i rfl z =
      (bLoc P hFull n hh hSs v₀.1).f i i rfl (z (.inr ⟨v₀.1, P.hS (n + 1) v₀.2, h⟩)) := by
  simp only [bLw, h, ↓reduceDIte]
  rfl

/-- **`b′_L` is bijective in every degree.** PROVED. -/
theorem bL_bijective [Fintype (Places C.K (P.S₀ (n + 1)))] [Fintype P.ι]
    (hsrc : Function.Bijective (srcIdx P n hpl)) (i : ℤ) :
    Function.Bijective ((bL P hFull n hh hSs hpl).f i i rfl) := by
  let _ : DecidableEq (StIdx P n) := Classical.decEq _
  refine (piBcInv_bijective _ _ i).comp ((piLift_bijective_of_equiv' _ (Equiv.ofBijective _ hsrc)
    i ?_).comp (sumJoin_bijective _ _ i))
  rintro (v₀ | j)
  · by_cases h : v₀.1 ∈ S
    · exact ⟨.inl ⟨v₀.1, h⟩, srcIdx_inl_pos P n hpl v₀ h, _,
        bLoc_bijective P hFull n hh hSs v₀.1 i, fun z => bLw_inl_pos P hFull n hh hSs hpl v₀ h i z⟩
    · exact ⟨.inr ⟨v₀.1, P.hS (n + 1) v₀.2, h⟩, srcIdx_inl_neg P n hpl v₀ h, _,
        bLoc_bijective P hFull n hh hSs v₀.1 i, fun z => bLw_inl_neg P hFull n hh hSs hpl v₀ h i z⟩
  · exact ⟨.inl ⟨P.pl j, hpl j⟩, rfl, _, bLoc_bijective P hFull n hh hSs (P.pl j) i,
      fun z => rfl⟩

variable (hPk : P.Pk ⊆ S) (ch : ChainInput P hFull n hh hSs)

open scoped Classical in
theorem bUw_inl_pos (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∈ S) (i : ℤ)
    (z : (piCx (Sum.elim (AU hFull n) (BL P n hSs))).X i) :
    (bUw P hFull n hh hSs hpl hPk hkum ch (.inl v₀)).f i i rfl z =
      ((oldCondMap P hFull n hh hSs hkum v₀).F.bc (fib0_algebraMap (n + 1))
        (fib0_t (n + 1))).f i i rfl (z (.inl ⟨v₀.1, h⟩)) := by
  simp only [bUw, h, ↓reduceDIte]
  rfl

open scoped Classical in
theorem bUw_inl_neg (v₀ : Places C.K (P.S₀ (n + 1))) (h : v₀.1 ∉ S) (i : ℤ)
    (z : (piCx (Sum.elim (AU hFull n) (BL P n hSs))).X i) :
    (bUw P hFull n hh hSs hpl hPk hkum ch (.inl v₀)).f i i rfl z =
      (gcomp (bcHom (Rz (n + 1)) (condCast (famCond_full P n v₀ fun hP => h (hPk hP))))
        (bLoc P hFull n hh hSs v₀.1)).f i i rfl (z (.inr ⟨v₀.1, P.hS (n + 1) v₀.2, h⟩)) := by
  simp only [bUw, h, ↓reduceDIte]
  rfl

/-- **`b′_U` has bound `μ_c = ∏_j μ_j`.** PROVED. -/
theorem bU_gLamQI [Fintype (Places C.K (P.S₀ (n + 1)))] [Fintype P.ι]
    (hSPk : ∀ v₀ : Places C.K (P.S₀ (n + 1)), v₀.1 ∈ S → v₀.1 ∈ P.Pk)
    (hleaf : ZInQ.Contrib.OneProof.Ms7Mx.E4.ChainKummerUnramified P hFull)
    (hsrc : Function.Bijective (srcIdx P n hpl)) :
    GLamQI (bU P hFull n hh hSs hpl hPk hkum ch)
      (∏ j : P.ι × Bool, algebraMap ℤ_[2] (Rz (n + 1)) (chainMu P S j)) Set.univ := by
  let _ : DecidableEq (StIdx P n) := Classical.decEq _
  have h1 := gLamQI_one_of_bijective _ (sumJoin_bijective (AU hFull n) (BL P n hSs))
  have h3 := gLamQI_piBcInv (Rz (n + 1)) (CU P n)
  have h2 : GLamQI (piLift (bUw P hFull n hh hSs hpl hPk hkum ch))
      (∏ j : P.ι × Bool, algebraMap ℤ_[2] (Rz (n + 1)) (chainMu P S j)) Set.univ := by
    refine gLamQI_piLift_of_equiv' _ (Equiv.ofBijective _ hsrc) ?_
    rintro (v₀ | j)
    · by_cases h : v₀.1 ∈ S
      · exact ⟨.inl ⟨v₀.1, h⟩, srcIdx_inl_pos P n hpl v₀ h, _,
          GLamQI.of_dvd (gLamQI_one_of_bijective _
            (oldCond_bc_bijective P hFull n hh hSs hkum v₀ (hSPk v₀ h))) (one_dvd _),
          fun i z => bUw_inl_pos P hFull n hh hSs hkum hpl hPk ch v₀ h i z⟩
      · exact ⟨.inr ⟨v₀.1, P.hS (n + 1) v₀.2, h⟩, srcIdx_inl_neg P n hpl v₀ h, _,
          GLamQI.of_dvd (gLamQI_one_of_bijective _ fun i =>
            (bcHom_condCast_bijective (Rz (n + 1)) _ i).comp
              (bLoc_bijective P hFull n hh hSs v₀.1 i)) (one_dvd _),
          fun i z => bUw_inl_neg P hFull n hh hSs hkum hpl hPk ch v₀ h i z⟩
    · exact ⟨.inl ⟨P.pl j, hpl j⟩, rfl, _,
        GLamQI.of_dvd (ZInQ.Contrib.OneProof.Ms3StageInverseChain.chainCondModT_bc_gLamQI P hFull
          n hh hSs ch j (hleaf j)) (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)),
        fun i z => rfl⟩
  exact GLamQI.of_dvd (h3.comp (h2.comp h1)) (by rw [one_mul, mul_one])

end Stage

end ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota
