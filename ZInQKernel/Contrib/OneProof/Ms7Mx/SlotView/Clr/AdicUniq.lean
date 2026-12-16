import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Uniqueness of adic completions with a common dense subring

Two rings `S`, `T`, complete and separated for ideals `JS`, `JT`, both receiving a ring `R`
whose image is dense modulo every power (`JS ^ n`, resp. `JT ^ n`) and whose elements lie in
`JS ^ n` exactly when they lie in `JT ^ n` (both in the image), are isomorphic over `R`.

* `adicLimMap` (definition): the map `S → T`, the limit of the images of approximants;
* `adicLimMap_sub_mem` (PROVED): an approximant modulo `JS ^ n` maps to an approximant modulo
  `JT ^ n`;
* `adicLimMap_algebraMap` (PROVED), `adicLimHom` (definition, a ring homomorphism);
* **`adicLimEquiv`** (definition): the ring isomorphism, with `adicLimEquiv_apply_fS` (PROVED).

Only the ideal-theoretic completeness `IsAdicComplete` is used; no topology. Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  (fS : R →+* S) (fT : R →+* T) (JS : Ideal S) (JT : Ideal T)

theorem pow_smul_top_eq (J : Ideal S) (n : ℕ) : J ^ n • (⊤ : Submodule S S) = J ^ n := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

theorem sModEq_iff_sub_mem (J : Ideal S) (n : ℕ) (a b : S) :
    a ≡ b [SMOD J ^ n • (⊤ : Submodule S S)] ↔ a - b ∈ J ^ n := by
  rw [SModEq.sub_mem, pow_smul_top_eq]

/-- The hypotheses: density modulo every power, and transfer of membership along `R`. -/
structure AdicDense : Prop where
  dense : ∀ (n : ℕ) (s : S), ∃ r : R, s - fS r ∈ JS ^ n
  transfer : ∀ (n : ℕ) (r : R), fS r ∈ JS ^ n → fT r ∈ JT ^ n

variable {fS fT JS JT}

/-- An approximant of `s` modulo `JS ^ n`. -/
def approx (H : AdicDense fS fT JS JT) (s : S) (n : ℕ) : R := (H.dense n s).choose

theorem approx_spec (H : AdicDense fS fT JS JT) (s : S) (n : ℕ) :
    s - fS (approx H s n) ∈ JS ^ n :=
  (H.dense n s).choose_spec

theorem approx_cauchy (H : AdicDense fS fT JS JT) (s : S) {m n : ℕ} (hmn : m ≤ n) :
    fT (approx H s m) - fT (approx H s n) ∈ JT ^ m := by
  rw [← map_sub]
  apply H.transfer
  have h1 := approx_spec H s m
  have h2 : s - fS (approx H s n) ∈ JS ^ m := Ideal.pow_le_pow_right hmn (approx_spec H s n)
  have : fS (approx H s m - approx H s n) = (s - fS (approx H s n)) - (s - fS (approx H s m)) := by
    rw [map_sub]
    ring
  rw [this]
  exact Ideal.sub_mem _ h2 h1

variable [IsAdicComplete JT T]

/-- **The limit map** `S → T`. -/
def adicLimMap (H : AdicDense fS fT JS JT) (s : S) : T :=
  (IsPrecomplete.prec (I := JT) (M := T) inferInstance
    (f := fun n => fT (approx H s n)) fun {m _} hmn =>
      (sModEq_iff_sub_mem JT m _ _).mpr (approx_cauchy H s hmn)).choose

theorem adicLimMap_spec (H : AdicDense fS fT JS JT) (s : S) (n : ℕ) :
    fT (approx H s n) - adicLimMap H s ∈ JT ^ n :=
  (sModEq_iff_sub_mem JT n _ _).mp
    ((IsPrecomplete.prec (I := JT) (M := T) inferInstance
      (f := fun n => fT (approx H s n)) fun {m _} hmn =>
        (sModEq_iff_sub_mem JT m _ _).mpr (approx_cauchy H s hmn)).choose_spec n)

/-- **An approximant modulo `JS ^ n` maps to an approximant modulo `JT ^ n`.** PROVED. -/
theorem adicLimMap_sub_mem (H : AdicDense fS fT JS JT) {s : S} {r : R} {n : ℕ}
    (h : s - fS r ∈ JS ^ n) : adicLimMap H s - fT r ∈ JT ^ n := by
  have h1 := adicLimMap_spec H s n
  have h2 : fT (approx H s n) - fT r ∈ JT ^ n := by
    rw [← map_sub]
    apply H.transfer
    have : fS (approx H s n - r) = (s - fS r) - (s - fS (approx H s n)) := by
      rw [map_sub]
      ring
    rw [this]
    exact Ideal.sub_mem _ h (approx_spec H s n)
  have : adicLimMap H s - fT r =
      (fT (approx H s n) - fT r) - (fT (approx H s n) - adicLimMap H s) := by ring
  rw [this]
  exact Ideal.sub_mem _ h2 h1

theorem eq_of_forall_sub_mem {a b : T} (h : ∀ n : ℕ, a - b ∈ JT ^ n) : a = b := by
  have h0 := IsHausdorff.haus (I := JT) (M := T) inferInstance (a - b) fun n =>
    (sModEq_iff_sub_mem JT n _ _).mpr (by rw [sub_zero]; exact h n)
  exact sub_eq_zero.mp h0

theorem adicLimMap_algebraMap (H : AdicDense fS fT JS JT) (r : R) : adicLimMap H (fS r) = fT r :=
  eq_of_forall_sub_mem (JT := JT) fun n =>
    adicLimMap_sub_mem H (by rw [sub_self]; exact Ideal.zero_mem _)

/-- The limit map is a ring homomorphism. -/
def adicLimHom (H : AdicDense fS fT JS JT) : S →+* T where
  toFun := adicLimMap H
  map_one' := by
    rw [← map_one fS, adicLimMap_algebraMap, map_one]
  map_mul' s s' := by
    refine eq_of_forall_sub_mem (JT := JT) fun n => ?_
    obtain ⟨r, hr⟩ := H.dense n s
    obtain ⟨r', hr'⟩ := H.dense n s'
    have hm : s * s' - fS (r * r') ∈ JS ^ n := by
      have : s * s' - fS (r * r') = s * (s' - fS r') + fS r' * (s - fS r) := by
        rw [map_mul]
        ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hr') (Ideal.mul_mem_left _ _ hr)
    have a := adicLimMap_sub_mem H hm
    have b := adicLimMap_sub_mem H hr
    have c := adicLimMap_sub_mem H hr'
    have : adicLimMap H (s * s') - adicLimMap H s * adicLimMap H s' =
        (adicLimMap H (s * s') - fT (r * r')) - adicLimMap H s * (adicLimMap H s' - fT r') -
          fT r' * (adicLimMap H s - fT r) := by
      rw [map_mul]
      ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ a (Ideal.mul_mem_left _ _ c)) (Ideal.mul_mem_left _ _ b)
  map_zero' := by
    rw [← map_zero fS, adicLimMap_algebraMap, map_zero]
  map_add' s s' := by
    refine eq_of_forall_sub_mem (JT := JT) fun n => ?_
    obtain ⟨r, hr⟩ := H.dense n s
    obtain ⟨r', hr'⟩ := H.dense n s'
    have hm : s + s' - fS (r + r') ∈ JS ^ n := by
      have : s + s' - fS (r + r') = (s - fS r) + (s' - fS r') := by
        rw [map_add]
        ring
      rw [this]
      exact Ideal.add_mem _ hr hr'
    have a := adicLimMap_sub_mem H hm
    have b := adicLimMap_sub_mem H hr
    have c := adicLimMap_sub_mem H hr'
    have : adicLimMap H (s + s') - (adicLimMap H s + adicLimMap H s') =
        (adicLimMap H (s + s') - fT (r + r')) - (adicLimMap H s - fT r) -
          (adicLimMap H s' - fT r') := by
      rw [map_add]
      ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ a b) c

theorem adicLimHom_apply (H : AdicDense fS fT JS JT) (s : S) : adicLimHom H s = adicLimMap H s :=
  rfl

theorem adicLimHom_algebraMap (H : AdicDense fS fT JS JT) (r : R) : adicLimHom H (fS r) = fT r :=
  adicLimMap_algebraMap H r

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  {fS : R →+* S} {fT : R →+* T} {JS : Ideal S} {JT : Ideal T}
  [IsAdicComplete JS S] [IsAdicComplete JT T]

theorem adicLimHom_comp (H : AdicDense fS fT JS JT) (H' : AdicDense fT fS JT JS) (s : S) :
    adicLimHom H' (adicLimHom H s) = s := by
  refine eq_of_forall_sub_mem (JT := JS) fun n => ?_
  obtain ⟨r, hr⟩ := H.dense n s
  have a := adicLimMap_sub_mem H hr
  have b := adicLimMap_sub_mem H' a
  have : adicLimHom H' (adicLimHom H s) - s =
      (adicLimMap H' (adicLimMap H s) - fS r) - (s - fS r) := by
    rw [adicLimHom_apply, adicLimHom_apply]
    ring
  rw [this]
  exact Ideal.sub_mem _ b hr

/-- **The ring isomorphism of two completions** of a common dense subring. -/
def adicLimEquiv (H : AdicDense fS fT JS JT) (H' : AdicDense fT fS JT JS) : S ≃+* T :=
  RingEquiv.ofRingHom (adicLimHom H) (adicLimHom H')
    (RingHom.ext fun t => adicLimHom_comp H' H t)
    (RingHom.ext fun s => adicLimHom_comp H H' s)

theorem adicLimEquiv_apply (H : AdicDense fS fT JS JT) (H' : AdicDense fT fS JT JS) (s : S) :
    adicLimEquiv H H' s = adicLimHom H s :=
  rfl

theorem adicLimEquiv_apply_fS (H : AdicDense fS fT JS JT) (H' : AdicDense fT fS JT JS) (r : R) :
    adicLimEquiv H H' (fS r) = fT r :=
  adicLimHom_algebraMap H r

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView.Clr
