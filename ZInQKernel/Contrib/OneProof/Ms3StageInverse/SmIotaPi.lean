import ZInQKernel.Contrib.OneProof.Ms3StageInverse.ProdBound
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SelFive
import ZInQKernel.Contrib.OneProof.Ms7Mx.Shared.GCxTools

/-!
# si · `sm_ι_factor`: maps into a product through a bijection of the places

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5342): the identification of the full model
of the switch with the stage data acts place by place, through the bijection between the places
of the two models (the old places of the Kummer support and the new places at the moving prime
on one side; the old places of the stage and the places of the chain on the other).

* `gLamQI_piLift_of_equiv` (PROVED): a map into a product whose `w`-th component factors through
  the `e w`-th projection by a map of bound `1`, for a bijection `e`, has bound `1`.
* `piLift_bijective_of_equiv` (PROVED): the same with bijective components.
* `piBcInv` (definition), `piBcInv_bijective`, `gLamQI_piBcInv` (PROVED): the inverse of the
  identification `B ⊗ ∏_w C_w ≅ ∏_w B ⊗ C_w` over a finite index, as a chain map.

Kinds: definitions and PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota

open TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex (piCx piLift prodCx)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx)

section Pi

variable {k : Type} [CommRing k]

/-- **A map into a product through a bijection of the indices, with components of bound `μ`,
has bound `μ`.** PROVED. -/
theorem gLamQI_piLift_of_equiv {I J : Type} {A : I → GCx k} {C : J → GCx k}
    (F : ∀ w, GHom (piCx A) (C w)) (e : J ≃ I) {μ : k}
    (hF : ∀ w, ∃ c : GHom (A (e w)) (C w), GLamQI c μ Set.univ ∧
      ∀ (n : ℤ) (x : (piCx A).X n), (F w).f n n rfl x = c.f n n rfl (x (e w))) :
    GLamQI (piLift F) μ Set.univ := by
  choose c hc hcF using hF
  constructor
  · intro j _ i hij x hx y hy
    have hxv : ∀ w, (A (e w)).d j (j + 1) rfl (x (e w)) = 0 := fun w => congrFun hx (e w)
    have hyv : ∀ w, (c w).f j j rfl (x (e w)) = (C w).d i j hij (y w) := fun w =>
      (hcF w j x).symm.trans (congrFun hy w)
    choose x' hx' using fun w =>
      (hc w).ker j (Set.mem_univ j) i hij (x (e w)) (hxv w) (y w) (hyv w)
    refine ⟨Equiv.piCongrLeft (fun t => (A t).X i) e x', funext fun t => ?_⟩
    obtain ⟨w, rfl⟩ := e.surjective t
    change (A (e w)).d i j hij (Equiv.piCongrLeft (fun t => (A t).X i) e x' (e w)) =
      μ • x (e w)
    rw [Equiv.piCongrLeft_apply_apply]
    exact hx' w
  · intro j _ i hij y hy
    have hyv : ∀ w, (C w).d j (j + 1) rfl (y w) = 0 := fun w => congrFun hy w
    choose x hx y' hxy using fun w => (hc w).coker j (Set.mem_univ j) i hij (y w) (hyv w)
    refine ⟨Equiv.piCongrLeft (fun t => (A t).X j) e x, funext fun t => ?_, y',
      funext fun w => ?_⟩
    · obtain ⟨w, rfl⟩ := e.surjective t
      change (A (e w)).d j (j + 1) rfl (Equiv.piCongrLeft (fun t => (A t).X j) e x (e w)) = 0
      rw [Equiv.piCongrLeft_apply_apply]
      exact hx w
    · have h1 : (F w).f j j rfl (Equiv.piCongrLeft (fun t => (A t).X j) e x) =
          (c w).f j j rfl (x w) :=
        (hcF w j _).trans
          (congrArg _ (Equiv.piCongrLeft_apply_apply (fun t => (A t).X j) e x w))
      change μ • y w = (F w).f j j rfl (Equiv.piCongrLeft (fun t => (A t).X j) e x) +
        (C w).d i j hij (y' w)
      exact (hxy w).trans (congrArg (· + (C w).d i j hij (y' w)) h1.symm)

/-- **A map into a product through a bijection of the indices, with bijective components, is
bijective.** PROVED. -/
theorem piLift_bijective_of_equiv {I J : Type} {A : I → GCx k} {C : J → GCx k}
    (F : ∀ w, GHom (piCx A) (C w)) (e : J ≃ I) (n : ℤ)
    (hF : ∀ w, ∃ c : (A (e w)).X n →ₗ[k] (C w).X n, Function.Bijective c ∧
      ∀ x : (piCx A).X n, (F w).f n n rfl x = c (x (e w))) :
    Function.Bijective ((piLift F).f n n rfl) := by
  choose c hc hcF using hF
  refine ⟨fun x y hxy => funext fun t => ?_, fun z => ?_⟩
  · obtain ⟨w, rfl⟩ := e.surjective t
    have h : (F w).f n n rfl x = (F w).f n n rfl y := congrFun hxy w
    rw [hcF, hcF] at h
    exact (hc w).1 h
  · choose x hx using fun w => (hc w).2 (z w)
    refine ⟨Equiv.piCongrLeft (fun t => (A t).X n) e x, funext fun w => ?_⟩
    change (F w).f n n rfl (Equiv.piCongrLeft (fun t => (A t).X n) e x) = z w
    have h1 : (F w).f n n rfl (Equiv.piCongrLeft (fun t => (A t).X n) e x) = c w (x w) :=
      (hcF w _).trans (congrArg _ (Equiv.piCongrLeft_apply_apply (fun t => (A t).X n) e x w))
    exact h1.trans (hx w)

/-- `gLamQI_piLift_of_equiv` with the index of each component named. PROVED. -/
theorem gLamQI_piLift_of_equiv' {I J : Type} {A : I → GCx k} {C : J → GCx k}
    (F : ∀ w, GHom (piCx A) (C w)) (e : J ≃ I) {μ : k}
    (hF : ∀ w, ∃ (i : I) (_ : e w = i) (c : GHom (A i) (C w)), GLamQI c μ Set.univ ∧
      ∀ (n : ℤ) (x : (piCx A).X n), (F w).f n n rfl x = c.f n n rfl (x i)) :
    GLamQI (piLift F) μ Set.univ :=
  gLamQI_piLift_of_equiv F e fun w => by
    obtain ⟨i, hi, c, hc, hcF⟩ := hF w
    subst hi
    exact ⟨c, hc, hcF⟩

/-- `piLift_bijective_of_equiv` with the index of each component named. PROVED. -/
theorem piLift_bijective_of_equiv' {I J : Type} {A : I → GCx k} {C : J → GCx k}
    (F : ∀ w, GHom (piCx A) (C w)) (e : J ≃ I) (n : ℤ)
    (hF : ∀ w, ∃ (i : I) (_ : e w = i) (c : (A i).X n →ₗ[k] (C w).X n), Function.Bijective c ∧
      ∀ x : (piCx A).X n, (F w).f n n rfl x = c (x i)) :
    Function.Bijective ((piLift F).f n n rfl) :=
  piLift_bijective_of_equiv F e n fun w => by
    obtain ⟨i, hi, c, hc, hcF⟩ := hF w
    subst hi
    exact ⟨c, hc, hcF⟩

end Pi

section Basic

variable {k : Type} [CommRing k]

/-- **A bound passes to its multiples.** PROVED. -/
theorem GLamQI.of_dvd {E F : GCx k} {f : GHom E F} {μ ν : k} {D : Set ℤ}
    (h : GLamQI f μ D) (hμν : μ ∣ ν) : GLamQI f ν D := by
  obtain ⟨c, rfl⟩ := hμν
  constructor
  · intro j hj i hij x hx y hy
    obtain ⟨x', hx'⟩ := h.ker j hj i hij x hx y hy
    exact ⟨c • x', by rw [map_smul, hx', smul_smul, mul_comm]⟩
  · intro j hj i hij y hy
    obtain ⟨x, hx, y', hxy⟩ := h.coker j hj i hij y hy
    refine ⟨c • x, by rw [map_smul, hx, smul_zero], c • y', ?_⟩
    rw [map_smul, map_smul, ← smul_add, ← hxy, smul_smul, mul_comm]

/-- **A chain map bijective in every degree has bound `1`.** PROVED. -/
theorem gLamQI_one_of_bijective {E F : GCx k} (f : GHom E F)
    (hf : ∀ n, Function.Bijective (f.f n n rfl)) : GLamQI f 1 Set.univ where
  ker j _ i hij x hx y hy := by
    obtain ⟨x', hx'⟩ := (hf i).2 y
    refine ⟨x', ?_⟩
    apply (hf j).1
    rw [one_smul, f.comm i j i j rfl hij hij rfl x', hx', hy]
  coker j _ i hij y hy := by
    obtain ⟨x, hx⟩ := (hf j).2 y
    refine ⟨x, ?_, 0, ?_⟩
    · apply (hf (j + 1)).1
      rw [f.comm j (j + 1) j (j + 1) rfl rfl rfl rfl x, hx, hy, map_zero]
    · rw [map_zero, add_zero, one_smul, hx]

end Basic

section Sum

variable {k : Type} [CommRing k] {ι₁ ι₂ : Type} (A : ι₁ → GCx k) (B : ι₂ → GCx k)

/-- `(x, y) ↦ (inl v ↦ x v, inr q ↦ y q)`, degreewise. Definition. -/
def sumJoinFun (n : ℤ) : (prodCx (piCx A) (piCx B)).X n →ₗ[k] (piCx (Sum.elim A B)).X n where
  toFun x t := match t with
    | .inl v => x.1 v
    | .inr q => x.2 q
  map_add' x y := by funext t; cases t <;> rfl
  map_smul' c x := by funext t; cases t <;> rfl

/-- **A product of two products as one product over the sum of the indices.** Definition. -/
def sumJoin : GHom (prodCx (piCx A) (piCx B)) (piCx (Sum.elim A B)) where
  f i j h := h ▸ sumJoinFun A B i
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    funext t
    cases t <;> rfl

theorem sumJoin_inl (n : ℤ) (x : (prodCx (piCx A) (piCx B)).X n) (v : ι₁) :
    (sumJoin A B).f n n rfl x (.inl v) = x.1 v :=
  rfl

theorem sumJoin_inr (n : ℤ) (x : (prodCx (piCx A) (piCx B)).X n) (q : ι₂) :
    (sumJoin A B).f n n rfl x (.inr q) = x.2 q :=
  rfl

/-- `sumJoin` is bijective in every degree. PROVED. -/
theorem sumJoin_bijective (n : ℤ) : Function.Bijective ((sumJoin A B).f n n rfl) :=
  ⟨fun x y h => Prod.ext (funext fun v => congrFun h (.inl v))
      (funext fun q => congrFun h (.inr q)),
    fun z => ⟨((fun v => z (.inl v), fun q => z (.inr q)) : (prodCx (piCx A) (piCx B)).X n),
      funext fun t => by cases t <;> rfl⟩⟩

end Sum

section PiBc

variable {R : Type} [CommRing R] (B : Type) [CommRing B] [Algebra R B]
  {J : Type} [Fintype J] [DecidableEq J] (C : J → GCx R)

/-- `B ⊗ ∏_w C_w ≅ ∏_w B ⊗ C_w` in one degree (Mathlib's `piRight`). Definition. -/
def piBcEquiv (n : ℤ) : (bcCx B (piCx C)).X n ≃ₗ[B] (piCx fun w => bcCx B (C w)).X n :=
  TensorProduct.piRight R B B (fun w => (C w).X n)

theorem piBcEquiv_tmul (n : ℤ) (c : B) (f : (piCx C).X n) :
    piBcEquiv B C n (c ⊗ₜ[R] f) = fun w => c ⊗ₜ[R] (show ∀ w, (C w).X n from f) w :=
  TensorProduct.piRightHom_tmul R B B (fun w => (C w).X n) c f

/-- `piBcEquiv` commutes with the differentials. PROVED. -/
theorem piBcEquiv_comm (a b : ℤ) (h : a + 1 = b) (x : (bcCx B (piCx C)).X a) :
    (piCx fun w => bcCx B (C w)).d a b h (piBcEquiv B C a x) =
      piBcEquiv B C b ((bcCx B (piCx C)).d a b h x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c f =>
    have e1 : (bcCx B (piCx C)).d a b h (c ⊗ₜ[R] f) = c ⊗ₜ[R] ((piCx C).d a b h f) :=
      LinearMap.baseChange_tmul _ _ _
    rw [e1, piBcEquiv_tmul, piBcEquiv_tmul]
    funext w
    exact LinearMap.baseChange_tmul _ _ _
  | add x y hx hy =>
    have e1 := (piBcEquiv B C a).map_add x y
    have e2 := ((bcCx B (piCx C)).d a b h).map_add x y
    have e3 := ((piCx fun w => bcCx B (C w)).d a b h).map_add (piBcEquiv B C a x)
      (piBcEquiv B C a y)
    have e4 := (piBcEquiv B C b).map_add ((bcCx B (piCx C)).d a b h x)
      ((bcCx B (piCx C)).d a b h y)
    calc _ = _ := congrArg ((piCx fun w => bcCx B (C w)).d a b h) e1
      _ = _ := e3
      _ = _ := by rw [hx, hy]
      _ = _ := e4.symm
      _ = _ := congrArg (piBcEquiv B C b) e2.symm

/-- **The inverse of `B ⊗ ∏_w C_w ≅ ∏_w B ⊗ C_w`** as a chain map. Definition. -/
def piBcInv : GHom (piCx fun w => bcCx B (C w)) (bcCx B (piCx C)) :=
  ZInQ.Contrib.OneProof.Ms7Mx.Shared.GHom.ofEquivSymm (piBcEquiv B C) (piBcEquiv_comm B C)

theorem piBcInv_f (n : ℤ) (x : (piCx fun w => bcCx B (C w)).X n) :
    (piBcInv B C).f n n rfl x = (piBcEquiv B C n).symm x :=
  rfl

theorem piBcEquiv_piBcInv (n : ℤ) (x : (piCx fun w => bcCx B (C w)).X n) :
    piBcEquiv B C n ((piBcInv B C).f n n rfl x) = x :=
  (piBcEquiv B C n).apply_symm_apply x

/-- `piBcInv` is bijective in every degree. PROVED. -/
theorem piBcInv_bijective (n : ℤ) : Function.Bijective ((piBcInv B C).f n n rfl) :=
  (piBcEquiv B C n).symm.bijective

/-- `piBcInv` has bound `1`. PROVED. -/
theorem gLamQI_piBcInv : GLamQI (piBcInv B C) 1 Set.univ :=
  gLamQI_one_of_quasiIso _ (ZInQ.Contrib.OneProof.Ms7Mx.Shared.quasiIso_ofEquivSymm _ _)
    Set.univ

end PiBc

section QI

variable {k : Type} [CommRing k]

/-- **A map of bound `1` in every degree has an acyclic cone.** PROVED. -/
theorem coneAcyclic_of_gLamQI_one {E F : GCx k} (f : GHom E F) (hf : GLamQI f 1 Set.univ) :
    ZInQ.Contrib.CloudB3RC53.SelmerDuality.GAcyclic (coneCx f) := by
  intro i j l hij hjl c hc
  obtain rfl : i = j - 1 := by omega
  obtain rfl : l = j + 1 := by omega
  obtain ⟨x, y⟩ := c
  have hx : E.d j (j + 1) rfl x = 0 := congrArg Prod.fst hc
  have hxy : f.f j (j + 1 - 1) (by omega) x - F.d (j - 1) (j + 1 - 1) (by omega) y = 0 :=
    congrArg Prod.snd hc
  have hy : f.f j j rfl x = F.d (j - 1) j (by omega) y := by
    have e1 : ∀ (m : ℤ) (h₁ : j = m) (h₂ : j - 1 + 1 = m),
        f.f j m h₁ x - F.d (j - 1) m h₂ y = 0 → f.f j j rfl x = F.d (j - 1) j (by omega) y := by
      intro m h₁ h₂ h
      subst h₁
      exact sub_eq_zero.mp h
    exact e1 _ _ _ hxy
  obtain ⟨x', hx'⟩ := hf.ker j (Set.mem_univ j) (j - 1) (by omega) x hx y hy
  rw [one_smul] at hx'
  have hz : F.d (j - 1) (j - 1 + 1) rfl (y - f.f (j - 1) (j - 1) rfl x') = 0 := by
    refine GCx.d_zero_congr F (by omega) rfl _ ?_
    rw [map_sub, ← f.comm (j - 1) j (j - 1) j rfl (by omega) (by omega) rfl x', hx', hy, sub_self]
  obtain ⟨a0, ha0, b0, hab⟩ := hf.coker (j - 1) (Set.mem_univ _) (j - 1 - 1) (by omega) _ hz
  rw [one_smul] at hab
  refine ⟨(x' + a0, -b0), Prod.ext ?_ ?_⟩
  · change E.d (j - 1) j _ (x' + a0) = x
    have e3 : E.d (j - 1) j (by omega) a0 = 0 := GCx.d_zero_congr E rfl (by omega) a0 ha0
    rw [map_add, hx', e3, add_zero]
  · change f.f (j - 1) (j - 1) _ (x' + a0) - F.d (j - 1 - 1) (j - 1) _ (-b0) = y
    rw [map_add, map_neg, sub_neg_eq_add, add_assoc, add_comm]
    exact eq_sub_iff_add_eq.mp hab.symm

/-- **A map of bound `1` in every degree is a quasi-isomorphism.** PROVED. -/
theorem quasiIso_of_gLamQI_one {E F : GCx k} (f : GHom E F) (hf : GLamQI f 1 Set.univ) :
    QuasiIso (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC f) :=
  (ZInQ.Contrib.RC53Assist.DKLocalAdapter.quasiIso_toCC_iff_coneAcyclic f).mpr
    (coneAcyclic_of_gLamQI_one f hf)

end QI

end ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota
