import ZInQKernel.Contrib.OneProof.Ms3StageInverseChain.ChainQI

/-!
# The chain places of the stage comparison: `H¹` surjectivity by counting

* `card_ker_eq_card_quotient_range` (PROVED): for an endomorphism of a finite module, the kernel and
  the cokernel have the same cardinality.
* `exists_add_smul_of_torsion_le` (PROVED): in a finite module `G`, a submodule `R` containing the
  `n`-torsion and with `R ∩ nG = nR` satisfies `R + nG = G`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverseChain

section Count

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]

/-- **Kernel and cokernel of an endomorphism of a finite module have the same size.** PROVED. -/
theorem card_ker_eq_card_quotient_range [Finite M] (φ : M →ₗ[A] M) :
    Nat.card (LinearMap.ker φ) = Nat.card (M ⧸ LinearMap.range φ) := by
  have h1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker φ)
  have h2 := Submodule.card_eq_card_quotient_mul_card (LinearMap.range φ)
  have h3 : Nat.card (M ⧸ LinearMap.ker φ) = Nat.card (LinearMap.range φ) :=
    Nat.card_congr (φ.quotKerEquivRange).toEquiv
  have hpos : 0 < Nat.card (LinearMap.range φ) := Nat.card_pos
  rw [h3] at h1
  have h4 : Nat.card (LinearMap.range φ) * Nat.card (LinearMap.ker φ) =
      Nat.card (LinearMap.range φ) * Nat.card (M ⧸ LinearMap.range φ) := by
    rw [mul_comm, ← h1, ← h2]
  exact Nat.eq_of_mul_eq_mul_left hpos h4

/-- **`R + nG = G`** for a submodule `R` of a finite module `G` containing the `n`-torsion with
`R ∩ nG = nR` (count: `|R/nR| = |R[n]| = |G[n]| = |G/nG|`). PROVED. -/
theorem exists_add_smul_of_torsion_le [Finite M] (n : A) (R : Submodule A M)
    (h1 : ∀ g : M, n • g = 0 → g ∈ R)
    (h2 : ∀ r ∈ R, ∀ g : M, r = n • g → ∃ r' ∈ R, r = n • r') (g : M) :
    ∃ r ∈ R, ∃ g' : M, g = r + n • g' := by
  let φ : M →ₗ[A] M := n • LinearMap.id
  let φR : R →ₗ[A] R := n • LinearMap.id
  let ψ : (R ⧸ LinearMap.range φR) →ₗ[A] (M ⧸ LinearMap.range φ) :=
    (LinearMap.range φR).mapQ (LinearMap.range φ) R.subtype (by
      rintro _ ⟨r, rfl⟩
      exact ⟨(r : M), rfl⟩)
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hr : (r : M) ∈ LinearMap.range φ := (Submodule.Quotient.mk_eq_zero _).1 hz
    obtain ⟨g0, hg0⟩ := hr
    obtain ⟨r', hr', hrr⟩ := h2 r r.2 g0 hg0.symm
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨⟨r', hr'⟩, Subtype.ext hrr.symm⟩
  have e1 := card_ker_eq_card_quotient_range φ
  have e2 := card_ker_eq_card_quotient_range φR
  have e3 : Nat.card (LinearMap.ker φR) = Nat.card (LinearMap.ker φ) := Nat.card_congr
    { toFun := fun y => ⟨((y : R) : M), LinearMap.mem_ker.2
        (congrArg Subtype.val (LinearMap.mem_ker.1 y.2))⟩
      invFun := fun y => ⟨⟨(y : M), h1 _ (LinearMap.mem_ker.1 y.2)⟩,
        LinearMap.mem_ker.2 (Subtype.ext (LinearMap.mem_ker.1 y.2))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Finite (M ⧸ LinearMap.range φ) :=
    Finite.of_surjective _ (Submodule.Quotient.mk_surjective (LinearMap.range φ))
  have hbij := hinj.bijective_of_nat_card_le (by rw [← e1, ← e2, e3])
  obtain ⟨z, hz⟩ := hbij.2 (Submodule.Quotient.mk g)
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hgr : g - (r : M) ∈ LinearMap.range φ := (Submodule.Quotient.eq _).1 hz.symm
  obtain ⟨g', hg'⟩ := hgr
  have hg'' : n • g' = g - (r : M) := hg'
  exact ⟨r, r.2, g', by rw [hg'']; abel⟩

/-- **`R + nG + N = G`** for `R = f(X)`, modulo a submodule `N` with finite quotient (the counting
lemma `exists_add_smul_of_torsion_le` on `G/N`). PROVED. -/
theorem exists_add_smul_mod {X : Type*} [AddCommMonoid X] [Module A X] (n : A) (N : Submodule A M)
    (f : X →ₗ[A] M) [Finite (M ⧸ N)]
    (h1 : ∀ m : M, n • m ∈ N → ∃ x, f x = m)
    (h2 : ∀ x m', f x - n • m' ∈ N → ∃ x', f x - n • f x' ∈ N) (m : M) :
    ∃ x, ∃ m' : M, m - (f x + n • m') ∈ N := by
  obtain ⟨q, hq, g', hg⟩ := exists_add_smul_of_torsion_le n ((LinearMap.range f).map N.mkQ)
    (fun g hg => by
      obtain ⟨x0, rfl⟩ := N.mkQ_surjective g
      have hx : n • x0 ∈ N := (Submodule.Quotient.mk_eq_zero N).1
        ((Submodule.Quotient.mk_smul N n x0).trans hg)
      obtain ⟨x, hx'⟩ := h1 x0 hx
      exact Submodule.mem_map.2 ⟨f x, LinearMap.mem_range_self f x, by rw [hx']⟩)
    (fun q hq g hqg => by
      obtain ⟨y, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_map.1 hq
      obtain ⟨x1, rfl⟩ := N.mkQ_surjective g
      have hx : f x - n • x1 ∈ N := (Submodule.Quotient.eq N).1
        (hqg.trans (Submodule.Quotient.mk_smul N n x1).symm)
      obtain ⟨x', hx'⟩ := h2 x x1 hx
      exact ⟨N.mkQ (f x'), Submodule.mem_map.2 ⟨f x', LinearMap.mem_range_self f x', rfl⟩,
        ((Submodule.Quotient.eq N).2 hx').trans (Submodule.Quotient.mk_smul N n (f x'))⟩)
    (N.mkQ m)
  obtain ⟨y, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_map.1 hq
  obtain ⟨m', rfl⟩ := N.mkQ_surjective g'
  refine ⟨x, m', (Submodule.Quotient.eq N).1 (hg.trans ?_)⟩
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_add]

end Count

open TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcCx_d Rz fib0)
open ZInQ.Contrib.OneProof.Ms3StageInverse (GLamQI)
open scoped PowerSeries.WithPiTopology
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralKummer
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (resUr frob eUr rel01)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (chnFrob chn_inertia_tate TateKummerUnramifiedAt chnToX
  stageCoefLoc chnIn0 chnIn1 chn_d_In0 chnEv0 chnEv1 chnEv1_d chnF0 chnF1 chnF0_apply chnF1_apply
  chn_iso_inv_hom chn_cocycle)

attribute [local instance] levTop fibAlg

section Surj

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n))

open scoped Classical in
/-- **The key lemma at `q = P.pl j`**, as a hypothesis: every unramified continuous `1`-cocycle
lies in `Z_q ⊔ B¹` (`ChainLift.mem_kummer_sup_of_ur`). Definition. -/
def KeyHyp (j : P.ι × Bool) : Prop :=
  ∀ u : contCochain ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1,
    contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1 u = 0 →
    (∀ σ : Gloc C.K (P.pl j), resUr C.K (P.pl j) σ = 1 →
      evAt S ((Ecurve ℓ).baseChange C.K) u σ = 0) →
    u ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
      contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))

open scoped Classical in
include hFull in
/-- **`d(const t)` is `2^s` times an element of `Z_q ⊔ B¹`** when `(F̃ − 1) t` vanishes at level
`s`. PROVED. -/
theorem dconst_div (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool) (hKEY : KeyHyp P hFull j)
    (u : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))
    (hp : (projLev s : TateS C.K S ((Ecurve ℓ).baseChange C.K) →+
      Lev C.K S ((Ecurve ℓ).baseChange C.K) s)
        ((frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) u) = 0) :
    ∃ w ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)),
      contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0
        (constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
          (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) u) = (2 : ℤ_[2]) ^ s • w := by
  have : ContinuousSub (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) :=
    inferInstanceAs (ContinuousSub (TateS C.K S ((Ecurve ℓ).baseChange C.K)))
  have hall : ∀ g : Gloc C.K (P.pl j), (projLev s : TateS C.K S ((Ecurve ℓ).baseChange C.K) →+
      Lev C.K S ((Ecurve ℓ).baseChange C.K) s) (g • u - u) = 0 :=
    proj_cocycle_eq_zero_of_frob (P.pl j) (fun g => g • u - u)
      ((continuous_id.smul continuous_const).sub continuous_const)
      (fun a b => by rw [mul_smul, smul_sub]; abel)
      (fun σ hσ => by
        have h3 : σ • u = u := chn_inertia_tate P hFull s hSs j σ hσ u
        rw [h3, sub_self])
      s hp
  have hval : ∀ g : Gloc C.K (P.pl j), evAt S ((Ecurve ℓ).baseChange C.K)
      (contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0
        (constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
          (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) u)) g = g • u - u := fun g =>
    cfun_contD_constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
      (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) u (fun _ => g)
  exact div_mem_sup P hFull s j hKEY _ (contD_contD 0 _)
    (fun σ hσ => by
      rw [hval]
      have h3 : σ • u = u := chn_inertia_tate P hFull s hSs j σ hσ u
      rw [h3, sub_self])
    (fun g => by rw [hval]; exact hall g)

omit [(Ecurve ℓ).IsElliptic] in
/-- `2^s • u` vanishes at level `s`. PROVED. -/
theorem projLev_two_pow_smul (s : ℕ) (u : TateS C.K S ((Ecurve ℓ).baseChange C.K)) :
    (projLev s : TateS C.K S ((Ecurve ℓ).baseChange C.K) →+
      Lev C.K S ((Ecurve ℓ).baseChange C.K) s) ((2 : ℤ_[2]) ^ s • u) = 0 :=
  Subtype.ext ((mem_ker_projLev_iff s _).2 ⟨u, rfl⟩)

include hFull in
/-- **`T₂E / (F̃ − 1)` is finite** (it is killed by `μ_j ≠ 0`). PROVED. -/
theorem finite_coker_frob (j : P.ι × Bool) (hμ : chainMu P S j ≠ 0) :
    Finite (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j) ⧸
      LinearMap.range (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)) := by
  have hT : HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K) := ⟨hFull⟩
  have hker : ∀ u : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j),
      (projLev (chainMu P S j).valuation : TateS C.K S ((Ecurve ℓ).baseChange C.K) →+
        Lev C.K S ((Ecurve ℓ).baseChange C.K) _) u = 0 →
      u ∈ LinearMap.range (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) := by
    intro u hu
    obtain ⟨Q, hQ⟩ := (mem_ker_projLev_iff _ _).1 (congrArg Subtype.val hu)
    refine ⟨adj2 (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)
      ((((PadicInt.unitCoeff hμ)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) • tqEquiv S ((Ecurve ℓ).baseChange C.K) (P.pl j) Q),
      ?_⟩
    rw [frobT_adj P hFull j, smul_smul]
    have hspec := PadicInt.unitCoeff_spec hμ
    have e : chainMu P S j * (((PadicInt.unitCoeff hμ)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) =
        (2 : ℤ_[2]) ^ (chainMu P S j).valuation := by
      calc chainMu P S j * (((PadicInt.unitCoeff hμ)⁻¹ : ℤ_[2]ˣ) : ℤ_[2])
          = ((PadicInt.unitCoeff hμ : ℤ_[2]) * ((2 : ℕ) : ℤ_[2]) ^ (chainMu P S j).valuation) *
              (((PadicInt.unitCoeff hμ)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) := by rw [← hspec]
        _ = (2 : ℤ_[2]) ^ (chainMu P S j).valuation := by
          rw [mul_comm, ← mul_assoc, Units.inv_mul, one_mul, Nat.cast_ofNat]
    rw [e]
    exact hQ
  have hfin : Finite (Lev C.K S ((Ecurve ℓ).baseChange C.K) (chainMu P S j).valuation) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_lev]; positivity)
  refine Finite.of_surjective (fun l : Lev C.K S ((Ecurve ℓ).baseChange C.K)
      (chainMu P S j).valuation => Submodule.Quotient.mk
        (((projLev_surjective _ l).choose : TateS C.K S ((Ecurve ℓ).baseChange C.K)) :
          Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))) ?_
  intro z
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  refine ⟨projLev _ ((tqEquiv S _ (P.pl j)).symm t), (Submodule.Quotient.eq _).2 (hker _ ?_)⟩
  have h := (projLev_surjective (K := C.K) (S := S) (W := (Ecurve ℓ).baseChange C.K)
    (chainMu P S j).valuation
    (projLev (chainMu P S j).valuation ((tqEquiv S _ (P.pl j)).symm t))).choose_spec
  exact (map_sub (projLev (chainMu P S j).valuation : TateS C.K S ((Ecurve ℓ).baseChange C.K) →+
    Lev C.K S ((Ecurve ℓ).baseChange C.K) _) _ ((tqEquiv S _ (P.pl j)).symm t)).trans
      (by rw [h, sub_self])

open scoped Classical in
/-- **The value at `F̃`** on `Z_q ⊔ B¹`. Definition. -/
def evFrob (j : P.ι × Bool) :
    ↥(tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))) →ₗ[ℤ_[2]]
      Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j) where
  toFun c := evAt S ((Ecurve ℓ).baseChange C.K) c.1 (chnFrob (P.pl j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in
theorem evFrob_apply (j : P.ι × Bool)
    (c : ↥(tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)))) :
    evFrob P hFull j c = evAt S ((Ecurve ℓ).baseChange C.K) c.1 (chnFrob (P.pl j)) :=
  rfl

open scoped Classical in
include hFull in
/-- **The `2^s`-torsion of `T₂E/(F̃ − 1)` consists of Frobenius values of `Z_q ⊔ B¹`.** PROVED. -/
theorem torsion_frob (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (hKEY : KeyHyp P hFull j) (u : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))
    (h2u : (2 : ℤ_[2]) ^ s • u ∈
      LinearMap.range (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)) :
    ∃ c : ↥(tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))),
      evAt S ((Ecurve ℓ).baseChange C.K) c.1 (chnFrob (P.pl j)) = u := by
  obtain ⟨t0, ht0⟩ := h2u
  have hp : (projLev s : TateS C.K S ((Ecurve ℓ).baseChange C.K) →+
      Lev C.K S ((Ecurve ℓ).baseChange C.K) s)
        ((frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) t0) = 0 := by
    rw [ht0]
    exact projLev_two_pow_smul s u
  obtain ⟨w, hw, hdw⟩ := dconst_div P hFull s hSs j hKEY t0 hp
  refine ⟨⟨w, hw⟩, ?_⟩
  have e : (2 : ℤ_[2]) ^ s • evAt S ((Ecurve ℓ).baseChange C.K) w (chnFrob (P.pl j)) =
      (2 : ℤ_[2]) ^ s • u := by
    rw [← ht0]
    have e1 := congrArg (fun c => evAt S ((Ecurve ℓ).baseChange C.K) c (chnFrob (P.pl j))) hdw
    have e2 := cfun_contD_constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
      (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) t0 (fun _ => chnFrob (P.pl j))
    exact e1.symm.trans e2
  have e3 : (2 : ℤ_[2]) ^ s • (evAt S ((Ecurve ℓ).baseChange C.K) w (chnFrob (P.pl j)) - u) = 0 := by
    rw [smul_sub, e, sub_self]
  exact sub_eq_zero.1 (tq_eq_zero_of_smul P hFull j (pow_ne_zero _ two_ne_zero) e3)

open scoped Classical in
include hFull in
/-- The cochain part of `frobVal_div`. PROVED. -/
theorem frobVal_div_core (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (hKEY : KeyHyp P hFull j)
    (c : ↥(tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))))
    (t0 u : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))
    (ht0 : (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) t0 =
      evAt S ((Ecurve ℓ).baseChange C.K) c.1 (chnFrob (P.pl j)) - (2 : ℤ_[2]) ^ s • u) :
    ∃ w' ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)),
      (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) t0 =
        evAt S ((Ecurve ℓ).baseChange C.K) c.1 (chnFrob (P.pl j)) -
          (2 : ℤ_[2]) ^ s • evAt S ((Ecurve ℓ).baseChange C.K) w' (chnFrob (P.pl j)) := by
  have hdc := (mem_sup_ur P hFull s hSs j hleaf c.1 c.2).1
  have hIc := (mem_sup_ur P hFull s hSs j hleaf c.1 c.2).2
  have hp0 : evAt S ((Ecurve ℓ).baseChange C.K) c.1 (chnFrob (P.pl j)) -
      (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) t0 = (2 : ℤ_[2]) ^ s • u := by
    rw [ht0, sub_sub_cancel]
  have hp : (projLev s : TateS C.K S ((Ecurve ℓ).baseChange C.K) →+
      Lev C.K S ((Ecurve ℓ).baseChange C.K) s)
        (evAt S ((Ecurve ℓ).baseChange C.K) c.1 (chnFrob (P.pl j)) -
          (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) t0) = 0 :=
    (congrArg _ hp0).trans (projLev_two_pow_smul s u)
  obtain ⟨w', hw', hcw⟩ := h1_div P hFull s hSs j hKEY c.1 t0 hdc hIc hp
  refine ⟨w', hw', ?_⟩
  have e := congrArg (fun z => evAt S ((Ecurve ℓ).baseChange C.K) z (chnFrob (P.pl j))) hcw
  have e1 := evAt_sub_dconst P j c.1 t0 (chnFrob (P.pl j))
  have e2 : (2 : ℤ_[2]) ^ s • evAt S ((Ecurve ℓ).baseChange C.K) w' (chnFrob (P.pl j)) =
      evAt S ((Ecurve ℓ).baseChange C.K) c.1 (chnFrob (P.pl j)) -
        (chnFrob (P.pl j) • t0 - t0) := e.symm.trans e1
  show chnFrob (P.pl j) • t0 - t0 = _
  rw [e2]
  abel

open scoped Classical in
include hFull in
/-- **A Frobenius value divisible by `2^s` is `2^s` times a Frobenius value** (`H¹` injectivity
in the form `R ∩ 2^s G ⊆ 2^s R`). PROVED. -/
theorem frobVal_div (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (hKEY : KeyHyp P hFull j)
    (c : ↥(tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))))
    (u : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))
    (hrg : evAt S ((Ecurve ℓ).baseChange C.K) c.1 (chnFrob (P.pl j)) - (2 : ℤ_[2]) ^ s • u ∈
      LinearMap.range (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)) :
    ∃ c', evAt S ((Ecurve ℓ).baseChange C.K) c.1 (chnFrob (P.pl j)) -
        (2 : ℤ_[2]) ^ s • evAt S ((Ecurve ℓ).baseChange C.K) (c' :
          ↥(tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
            contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)))).1
          (chnFrob (P.pl j)) ∈
      LinearMap.range (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) := by
  obtain ⟨t0, ht0⟩ := hrg
  obtain ⟨w', hw', hcw⟩ := frobVal_div_core P hFull s hSs j hleaf hKEY c t0 u ht0
  exact ⟨⟨w', hw'⟩, t0, hcw⟩

open scoped Classical in
include hFull in
/-- The torsion hypothesis of the count. PROVED. -/
theorem evFrob_h1 (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool) (hKEY : KeyHyp P hFull j)
    (m : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))
    (hm : (2 : ℤ_[2]) ^ s • m ∈
      LinearMap.range (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)) :
    ∃ c, evFrob P hFull j c = m :=
  torsion_frob P hFull s hSs j hKEY m hm

open scoped Classical in
include hFull in
/-- The divisibility hypothesis of the count, on representatives. PROVED. -/
theorem evFrob_h2_rep (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (hKEY : KeyHyp P hFull j)
    (c : ↥(tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))))
    (m' : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))
    (hmm : evFrob P hFull j c - (2 : ℤ_[2]) ^ s • m' ∈
      LinearMap.range (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)) :
    ∃ c', evFrob P hFull j c - (2 : ℤ_[2]) ^ s • evFrob P hFull j c' ∈
      LinearMap.range (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) :=
  frobVal_div P hFull s hSs j hleaf hKEY c m' hmm

open scoped Classical in
include hFull in
/-- **Every value is a Frobenius value of `Z_q ⊔ B¹` modulo `(F̃ − 1)` and `2^s`** (`H¹`
surjectivity, by counting in the finite module `T₂E/(F̃ − 1)`). PROVED. -/
theorem exists_frob_value (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (hKEY : KeyHyp P hFull j) (hμ : chainMu P S j ≠ 0)
    (t : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) :
    ∃ c : ↥(tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))),
      ∃ t' : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j),
        (projLev s : TateS C.K S ((Ecurve ℓ).baseChange C.K) →+
          Lev C.K S ((Ecurve ℓ).baseChange C.K) s)
          (evAt S ((Ecurve ℓ).baseChange C.K) c.1 (chnFrob (P.pl j)) - t -
            (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) t') = 0 := by
  have := finite_coker_frob P hFull j hμ
  obtain ⟨c, m', hm⟩ := exists_add_smul_mod ((2 : ℤ_[2]) ^ s)
    (LinearMap.range (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1))
    (evFrob P hFull j)
    (evFrob_h1 P hFull s hSs j hKEY) (evFrob_h2_rep P hFull s hSs j hleaf hKEY) t
  rw [evFrob_apply] at hm
  obtain ⟨t0, ht0⟩ := hm
  refine ⟨c, -t0, ?_⟩
  have e : evAt S ((Ecurve ℓ).baseChange C.K) c.1 (chnFrob (P.pl j)) - t -
      (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) (-t0) = -((2 : ℤ_[2]) ^ s • m') := by
    rw [map_neg, ht0]
    show _ - t - -(t - (evAt S ((Ecurve ℓ).baseChange C.K) c.1 (chnFrob (P.pl j)) +
      (2 : ℤ_[2]) ^ s • m')) = _
    abel
  have e2 : (projLev s : TateS C.K S ((Ecurve ℓ).baseChange C.K) →+
      Lev C.K S ((Ecurve ℓ).baseChange C.K) s) (-((2 : ℤ_[2]) ^ s •
        (tqEquiv S ((Ecurve ℓ).baseChange C.K) (P.pl j)).symm m')) = 0 :=
    (map_neg _ _).trans ((congrArg Neg.neg (projLev_two_pow_smul s _)).trans neg_zero)
  exact (congrArg (projLev s : TateS C.K S ((Ecurve ℓ).baseChange C.K) →+
      Lev C.K S ((Ecurve ℓ).baseChange C.K) s) e).trans e2

open scoped Classical in
/-- The image of a Frobenius value under the chain map in degree `1`. PROVED. -/
theorem one_tmul_chnF1_ofCondOne (s : ℕ) (j : P.ι × Bool)
    (c : ↥(tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)))) :
    (1 : Rz s) ⊗ₜ[StageRing s] chnF1 P hFull s j
        (ofCondOne (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
          (tateKummerZ_cocycle _ hFull (P.pl j)) c) =
      (chnIn1 P s j).baseChange (Rz s)
        (coefT P hFull s j (evAt S ((Ecurve ℓ).baseChange C.K) c.1 (chnFrob (P.pl j)))) := by
  rw [chnF1_apply]
  exact (LinearMap.baseChange_tmul _ _ _).symm

include hFull in
/-- The coboundary of a coefficient in degree `0`. PROVED. -/
theorem d_one_tmul_chnIn0_coef (s : ℕ) (hh : Fam.h x = 1) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (t' : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) :
    ((genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).d 0 1
      rfl).baseChange (Rz s) ((1 : Rz s) ⊗ₜ[StageRing s]
        chnIn0 P s j (chnToX P s j (stageCoefLoc P hFull s (P.pl j) t'))) =
      (chnIn1 P s j).baseChange (Rz s)
        (coefT P hFull s j ((frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) t')) := by
  have hw' : coefT P hFull s j t' = (1 : Rz s) ⊗ₜ[StageRing s]
      chnToX P s j (stageCoefLoc P hFull s (P.pl j) t') := rfl
  rw [LinearMap.baseChange_tmul]
  change (1 : Rz s) ⊗ₜ[StageRing s]
    (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).d 0 1 rfl
      (chnIn0 P s j (chnToX P s j (stageCoefLoc P hFull s (P.pl j) t'))) = _
  rw [chn_d_In0, coefT_frob P hFull s hh hSs j, hw', ← one_tmul_frob_sub,
    LinearMap.baseChange_tmul]

open scoped Classical in
include hFull in
/-- The algebra of `H¹` surjectivity. PROVED. -/
theorem h1_surj_of (s : ℕ) (hh : Fam.h x = 1) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (w : (famX P s s j : Type)) (t : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))
    (ht : coefT P hFull s j t = (1 : Rz s) ⊗ₜ[StageRing s] w)
    (c : ↥(tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
        contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))))
    (t' : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))
    (hc0 : coefT P hFull s j (evAt S ((Ecurve ℓ).baseChange C.K) c.1 (chnFrob (P.pl j)) - t -
      (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) t') = 0) :
    (1 : Rz s) ⊗ₜ[StageRing s] chnIn1 P s j w = (1 : Rz s) ⊗ₜ[StageRing s] chnF1 P hFull s j
        (ofCondOne (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
          (tateKummerZ_cocycle _ hFull (P.pl j)) c) +
      ((genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).d 0 1
        rfl).baseChange (Rz s) ((1 : Rz s) ⊗ₜ[StageRing s]
          (-(chnIn0 P s j (chnToX P s j (stageCoefLoc P hFull s (P.pl j) t'))))) := by
  have hct : coefT P hFull s j (evAt S ((Ecurve ℓ).baseChange C.K) c.1 (chnFrob (P.pl j))) -
      coefT P hFull s j ((frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) t') =
      coefT P hFull s j t := by
    rw [map_sub, map_sub, sub_right_comm, sub_eq_zero] at hc0
    exact hc0
  rw [TensorProduct.tmul_neg, map_neg, one_tmul_chnF1_ofCondOne P hFull s j c,
    d_one_tmul_chnIn0_coef P hFull s hh hSs j t', ← sub_eq_add_neg, ← map_sub, hct, ht,
    LinearMap.baseChange_tmul]

open scoped Classical in
include hFull in
/-- **`H¹` surjectivity**: every `1`-cochain of the base-changed unramified condition is the
image of a cocycle of the base-changed Kummer condition, up to a coboundary. PROVED. -/
theorem h1_surjective (s : ℕ) (hh : Fam.h x = 1) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (hKEY : KeyHyp P hFull j) (hμ : chainMu P S j ≠ 0)
    (y1 : (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).X 1) :
    ∃ x1 : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X 1,
      ∃ y0 : (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).X 0,
        (1 : Rz s) ⊗ₜ[StageRing s] y1 = (1 : Rz s) ⊗ₜ[StageRing s] chnF1 P hFull s j x1 +
          ((genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).d 0 1
            rfl).baseChange (Rz s) ((1 : Rz s) ⊗ₜ[StageRing s] y0) := by
  obtain ⟨w, rfl⟩ := chnIn1_surjective P s j y1
  obtain ⟨t, ht⟩ := exists_coef_tmul P hFull s j ((1 : Rz s) ⊗ₜ[StageRing s] w)
  obtain ⟨c, t', hp⟩ := exists_frob_value P hFull s hSs j hleaf hKEY hμ t
  exact ⟨_, _, h1_surj_of P hFull s hh hSs j w t ht c t'
    ((coefT_eq_zero_iff P hFull s j _).2 hp)⟩

end Surj

section Assembly

open ZInQ.Contrib.OneProof.Ms7Mx.E4 (ModTHom bcSl_tmul chainInput_of ChainKummerUnramified chnF
  fib0_t fib0_algebraMap)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (isZero_X)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n))

open scoped Classical in
/-- The base change of the chain map of `E4.chainInput_of` at the place `j`. Definition. -/
def chainBc (hh : Fam.h x = 1) (n : ℕ) (hSs : S ⊆ P.S (n + 1)) (hpl : ∀ j, P.pl j ∈ S)
    (hleaf : ChainKummerUnramified P hFull) (j : P.ι × Bool) :
    GHom (bcCx (Rz (n + 1)) (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)))
      (bcCx (Rz (n + 1)) (genuineUq C.K (P.S (n + 1)) (StageRing (n + 1)) (P.place (n + 1) j)
        (famX P (n + 1) (n + 1) j))) :=
  letI := (fib0 (n + 1)).toAlgebra
  ((chainInput_of hh n hSs hpl hleaf).F j).bc (fib0_algebraMap (n + 1)) (fib0_t (n + 1))

open scoped Classical in
theorem chainBc_tmul (hh : Fam.h x = 1) (n : ℕ) (hSs : S ⊆ P.S (n + 1)) (hpl : ∀ j, P.pl j ∈ S)
    (hleaf : ChainKummerUnramified P hFull) (j : P.ι × Bool) (k : ℤ) (b : Rz (n + 1))
    (u : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X k) :
    (chainBc P hFull hh n hSs hpl hleaf j).f k k rfl (b ⊗ₜ[ℤ_[2]] u) =
      b ⊗ₜ[StageRing (n + 1)] chnF P hFull (n + 1) j k u :=
  bcSl_tmul _ (fib0_algebraMap (n + 1)) _ _ _

open scoped Classical in
/-- **The kernel field of the exact `D4`** (`H⁰` and `H¹` injectivity). PROVED. -/
theorem chainBc_ker (hh : Fam.h x = 1) (n : ℕ) (hSs : S ⊆ P.S (n + 1)) (hpl : ∀ j, P.pl j ∈ S)
    (hleaf : ChainKummerUnramified P hFull) (j : P.ι × Bool) (hKEY : KeyHyp P hFull j)
    (k i : ℤ) (hik : i + 1 = k)
    (u : Rz (n + 1) ⊗[ℤ_[2]] (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X k)
    (y : Rz (n + 1) ⊗[StageRing (n + 1)] (genuineUq C.K (P.S (n + 1)) (StageRing (n + 1))
      (P.place (n + 1) j) (famX P (n + 1) (n + 1) j)).X i)
    (hy : (chainBc P hFull hh n hSs hpl hleaf j).f k k rfl u =
      ((genuineUq C.K (P.S (n + 1)) (StageRing (n + 1)) (P.place (n + 1) j)
        (famX P (n + 1) (n + 1) j)).d i k hik).baseChange (Rz (n + 1)) y) :
    ∃ u' : Rz (n + 1) ⊗[ℤ_[2]] (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull
        (P.pl j)).X i,
      ((tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).d i k
        hik).baseChange (Rz (n + 1)) u' = (1 : Rz (n + 1)) • u := by
  rcases (show k = 0 ∨ k = 1 ∨ (k ≠ 0 ∧ k ≠ 1) by omega) with rfl | rfl | ⟨h0, h1⟩
  · obtain rfl : i = -1 := by omega
    have : Subsingleton ((genuineUq C.K (P.S (n + 1)) (StageRing (n + 1)) (P.place (n + 1) j)
        (famX P (n + 1) (n + 1) j)).X (-1)) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (isZero_X (frob (eUr C.K (P.place (n + 1) j).1) (famX P (n + 1) (n + 1) j)) (-1)
          (by omega) (by omega))
    rw [tensor_eq_zero_of_subsingleton y, map_zero] at hy
    obtain ⟨x0, rfl⟩ := exists_one_tmul (n + 1) u
    rw [chainBc_tmul] at hy
    refine ⟨0, ?_⟩
    rw [map_zero, one_smul]
    exact (h0_injective P hFull (n + 1) j x0 hy).symm
  · obtain rfl : i = 0 := by omega
    obtain ⟨x1, rfl⟩ := exists_one_tmul (n + 1) u
    obtain ⟨y0, rfl⟩ := exists_one_tmul_of_surjective (fib0_surjective (n + 1)) y
    rw [chainBc_tmul] at hy
    obtain ⟨x0, hx0⟩ := h1_injective P hFull (n + 1) hh hSs j (hleaf j) hKEY x1 y0 hy
    exact ⟨(1 : Rz (n + 1)) ⊗ₜ[ℤ_[2]] x0, by rw [one_smul]; exact hx0⟩
  · have := src_subsingleton P hFull j k h0 h1
    refine ⟨0, ?_⟩
    rw [map_zero, tensor_eq_zero_of_subsingleton u, smul_zero]

open scoped Classical in
/-- **The cokernel field of the exact `D4`** (`H⁰` and `H¹` surjectivity). PROVED. -/
theorem chainBc_coker (hh : Fam.h x = 1) (n : ℕ) (hSs : S ⊆ P.S (n + 1)) (hpl : ∀ j, P.pl j ∈ S)
    (hleaf : ChainKummerUnramified P hFull) (j : P.ι × Bool) (hKEY : KeyHyp P hFull j)
    (hμ : chainMu P S j ≠ 0) (k i : ℤ) (hik : i + 1 = k)
    (y : (bcCx (Rz (n + 1)) (genuineUq C.K (P.S (n + 1)) (StageRing (n + 1))
      (P.place (n + 1) j) (famX P (n + 1) (n + 1) j))).X k)
    (hy : (bcCx (Rz (n + 1)) (genuineUq C.K (P.S (n + 1)) (StageRing (n + 1))
      (P.place (n + 1) j) (famX P (n + 1) (n + 1) j))).d k (k + 1) rfl y = 0) :
    ∃ u : (bcCx (Rz (n + 1)) (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull
        (P.pl j))).X k,
      (bcCx (Rz (n + 1)) (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull
        (P.pl j))).d k (k + 1) rfl u = 0 ∧
      ∃ y' : (bcCx (Rz (n + 1)) (genuineUq C.K (P.S (n + 1)) (StageRing (n + 1))
          (P.place (n + 1) j) (famX P (n + 1) (n + 1) j))).X i,
        (1 : Rz (n + 1)) • y = (chainBc P hFull hh n hSs hpl hleaf j).f k k rfl u +
          (bcCx (Rz (n + 1)) (genuineUq C.K (P.S (n + 1)) (StageRing (n + 1))
            (P.place (n + 1) j) (famX P (n + 1) (n + 1) j))).d i k hik y' := by
  rcases (show k = 0 ∨ k = 1 ∨ (k ≠ 0 ∧ k ≠ 1) by omega) with rfl | rfl | ⟨h0, h1⟩
  · obtain ⟨y0, rfl⟩ := exists_one_tmul_of_surjective (fib0_surjective (n + 1)) y
    obtain ⟨x0, hd0, hfx⟩ := h0_surjective P hFull (n + 1) hh hSs j hKEY y0 hy
    refine ⟨(1 : Rz (n + 1)) ⊗ₜ[ℤ_[2]] x0, hd0, 0, ?_⟩
    rw [map_zero, add_zero]
    exact (one_smul _ _).trans (hfx.symm.trans
      (chainBc_tmul P hFull hh n hSs hpl hleaf j 0 1 x0).symm)
  · obtain rfl : i = 0 := by omega
    obtain ⟨y1, rfl⟩ := exists_one_tmul_of_surjective (fib0_surjective (n + 1)) y
    obtain ⟨x1, y0, he⟩ := h1_surjective P hFull (n + 1) hh hSs j (hleaf j) hKEY hμ y1
    have := src_subsingleton P hFull j (1 + 1) (by omega) (by omega)
    refine ⟨(1 : Rz (n + 1)) ⊗ₜ[ℤ_[2]] x1, tensor_eq_zero_of_subsingleton _,
      (1 : Rz (n + 1)) ⊗ₜ[StageRing (n + 1)] y0, ?_⟩
    exact (one_smul _ _).trans (he.trans (congrArg₂ (· + ·)
      (chainBc_tmul P hFull hh n hSs hpl hleaf j 1 1 x1).symm rfl))
  · have : Subsingleton ((genuineUq C.K (P.S (n + 1)) (StageRing (n + 1)) (P.place (n + 1) j)
        (famX P (n + 1) (n + 1) j)).X k) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (isZero_X (frob (eUr C.K (P.place (n + 1) j).1) (famX P (n + 1) (n + 1) j)) k h0 h1)
    refine ⟨0, map_zero _, 0, ?_⟩
    rw [tensor_eq_zero_of_subsingleton y, map_zero, map_zero, add_zero]
    exact one_smul _ _

open scoped Classical in
/-- **The exact `D4` at the produced input `E4.chainInput_of`**: the base change of the chain
map at a chain place is a quasi-isomorphism (`GLamQI … 1 Set.univ`), given the key lemma
`KeyHyp` at `q = P.pl j` and `μ_j ≠ 0`. PROVED. -/
theorem chainInput_of_bc_gLamQI_one (hh : Fam.h x = 1) (n : ℕ) (hSs : S ⊆ P.S (n + 1))
    (hpl : ∀ j, P.pl j ∈ S) (hleaf : ChainKummerUnramified P hFull) (j : P.ι × Bool)
    (hKEY : KeyHyp P hFull j) (hμ : chainMu P S j ≠ 0) :
    GLamQI (letI := (fib0 (n + 1)).toAlgebra
      ((chainInput_of hh n hSs hpl hleaf).F j).bc (fib0_algebraMap (n + 1)) (fib0_t (n + 1)))
      1 Set.univ where
  ker k _ i hik u _ y hy := chainBc_ker P hFull hh n hSs hpl hleaf j hKEY k i hik u y hy
  coker k _ i hik y hy := chainBc_coker P hFull hh n hSs hpl hleaf j hKEY hμ k i hik y hy

open scoped Classical in
/-- **The key lemma discharges `KeyHyp`** at a chain place over a prime `p ∤ 6ℓ`
(`ChainLift.mem_kummer_sup_of_ur`, from the three Milne inputs). PROVED. -/
theorem keyHyp_of_ur (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (hμ : chainMu P S j ≠ 0)
    (hPf : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneFiniteLocalDualityPrint)
    (hPL : ZInQ.Contrib.RC53Assist.DerivedKummer.MilneLocalDualityPrint)
    (q28 : ZInQ.Contrib.OneProof.Ms7E24.MilneADT_I_2_8_p26)
    {p : ℕ} (hp : p.Prime) (hpv : (p : 𝓞 C.K) ∈ (P.pl j).asIdeal) (hgood : ¬ (p : ℤ) ∣ 6 * ℓ) :
    KeyHyp P hFull j :=
  fun u hdu hI => mem_kummer_sup_of_ur P hFull s hSs j hleaf hμ hPf hPL q28 hp hpv hgood u hdu hI

end Assembly

end ZInQ.Contrib.OneProof.Ms3StageInverseChain
