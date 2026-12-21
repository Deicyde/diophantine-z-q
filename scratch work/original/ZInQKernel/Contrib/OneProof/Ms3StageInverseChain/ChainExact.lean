import ZInQKernel.Contrib.OneProof.Ms3StageInverseChain.ChainMu

/-!
# The chain places of the stage comparison: exactness (in progress)
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverseChain

open TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcCx_d Rz fib0)
open ZInQ.Contrib.OneProof.Ms3StageInverse (GLamQI)
open scoped PowerSeries.WithPiTopology
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralKummer
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (chnFrob chnToX stageCoefLoc stageCoef famMk stageTors)

attribute [local instance] levTop fibAlg

/-- `|ℤ₂/2^s| = 2^s`. PROVED. -/
theorem natCard_rz (s : ℕ) : Nat.card (Rz s) = 2 ^ s := by
  have hk : RingHom.ker (PadicInt.toZModPow (p := 2) s) = twoAdicStage s := by
    rw [PadicInt.ker_toZModPow]
    norm_num [twoAdicStage]
  rw [Nat.card_congr (Ideal.quotEquivOfEq hk.symm).toEquiv,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective
      (ZMod.ringHom_surjective (PadicInt.toZModPow (p := 2) s))).toEquiv, Nat.card_zmod]

theorem finite_rz (s : ℕ) : Finite (Rz s) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_rz]; positivity)

section Inj

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n))

/-- **The coefficient map at level `s` after the base change**: `t ↦ 1 ⊗ (1 ⊗ t)`. Definition. -/
def coefLev (s : ℕ) (j : P.ι × Bool) (t : Lev C.K S ((Ecurve ℓ).baseChange C.K) s) :
    Rz s ⊗[StageRing s] (famX P s s j).V :=
  (1 : Rz s) ⊗ₜ[StageRing s] chnToX P s j (famMk P s (1 ⊗ₜ[ℤ] stageTors P hFull s t))

theorem coefLev_projLev (s : ℕ) (j : P.ι × Bool)
    (u : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) :
    (1 : Rz s) ⊗ₜ[StageRing s] chnToX P s j (stageCoefLoc P hFull s (P.pl j) u) =
      coefLev P hFull s j (projLev s u) :=
  rfl

theorem coefLev_surjective (s : ℕ) (j : P.ι × Bool) : Function.Surjective (coefLev P hFull s j) :=
  fun y => by
    obtain ⟨u, hu⟩ := exists_coef_tmul P hFull s j y
    exact ⟨projLev s u, hu⟩

theorem natCard_coefTarget (s : ℕ) (j : P.ι × Bool) :
    Nat.card (Rz s ⊗[StageRing s] (famX P s s j).V) = (2 ^ s) ^ 2 := by
  refine (Nat.card_congr ((P.mcoefBasis s s).baseChange (Rz s)).equivFun.toEquiv).trans ?_
  rw [Nat.card_fun, natCard_rz, Nat.card_eq_fintype_card, Fintype.card_fin]

include hFull in
theorem coefLev_injective (s : ℕ) (j : P.ι × Bool) : Function.Injective (coefLev P hFull s j) := by
  have : HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K) := ⟨hFull⟩
  have hcard : Nat.card (Lev C.K S ((Ecurve ℓ).baseChange C.K) s) = (2 ^ s) ^ 2 := natCard_lev s
  have : Finite (Lev C.K S ((Ecurve ℓ).baseChange C.K) s) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  exact ((coefLev_surjective P hFull s j).bijective_of_nat_card_le
    (by rw [hcard, natCard_coefTarget])).1

end Inj

section Div

open ZInQ.Contrib.RC53Assist.Finiteness (mkCochain cochainFun_mkCochain)

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K}

/-- A map that is constant on the fibres of a continuous map to a discrete space is continuous.
PROVED. -/
theorem continuous_of_fibres {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] [TopologicalSpace Z] (g : X → Y) (hg : Continuous g) (h : X → Z)
    (hgh : ∀ a b, g b = g a → h b = h a) : Continuous h := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  refine (continuousAt_const (y := h a)).congr ?_
  filter_upwards [(hg.isOpen_preimage {g a} (isOpen_discrete _)).mem_nhds rfl] with b hb
  exact (hgh a b hb).symm

theorem pt_two_pow_smul (s n : ℕ) (Q : TateS K S W) :
    ((projLev (n + s) ((2 ^ s : ℕ) • Q) : Lev K S W (n + s)) : Pt K S W) =
      ((projLev n Q : Lev K S W n) : Pt K S W) := by
  rw [map_nsmul, AddSubgroup.coe_nsmul]
  exact TateS.two_pow_smul_pt Q n s

/-- **Division by `2^s` of a cochain all of whose values vanish at level `s`**: the quotient is
again continuous (its level-`n` part is read off the level-`(n+s)` part of the cochain). PROVED. -/
theorem exists_two_pow_smul_cochain (q : HeightOneSpectrum (𝓞 K)) (s : ℕ)
    (z : contCochain ℤ_[2] (Gloc K q) (Tq S W q) 1)
    (hz : ∀ y : Fin 1 → Gloc K q,
      (projLev s : TateS K S W →+ Lev K S W s) (cfun z y : Tq S W q) = 0) :
    ∃ w : contCochain ℤ_[2] (Gloc K q) (Tq S W q) 1,
      ∀ y, cfun z y = (2 : ℤ_[2]) ^ s • cfun w y := by
  choose f hf using fun y => (mem_ker_projLev_iff s (cfun z y : Tq S W q)).1
    (congrArg Subtype.val (hz y))
  have hcont : Continuous (fun y => (f y : Tq S W q)) := by
    refine continuous_induced_rng.2 (continuous_pi fun n => ?_)
    have hz' : Continuous (fun y => (cfun z y : Tq S W q)) := mem_contCochain.1 z.2
    refine continuous_of_fibres
      (fun y => (projLev (n + s) : TateS K S W →+ Lev K S W (n + s)) (cfun z y : Tq S W q))
      ((continuous_projLev (n + s)).comp hz') _ ?_
    intro a b hab
    apply Subtype.ext
    show ((projLev n (f b) : Lev K S W n) : Pt K S W) = ((projLev n (f a) : Lev K S W n) : Pt K S W)
    have hfa : (2 ^ s : ℕ) • f a = ((cfun z a : Tq S W q) : TateS K S W) := by
      rw [← Nat.cast_smul_eq_nsmul ℤ_[2], Nat.cast_pow, Nat.cast_ofNat]; exact hf a
    have hfb : (2 ^ s : ℕ) • f b = ((cfun z b : Tq S W q) : TateS K S W) := by
      rw [← Nat.cast_smul_eq_nsmul ℤ_[2], Nat.cast_pow, Nat.cast_ofNat]; exact hf b
    rw [← pt_two_pow_smul s n (f b), ← pt_two_pow_smul s n (f a), hfb, hfa]
    exact congrArg Subtype.val hab
  refine ⟨mkCochain (k := ℤ_[2]) (G := Gloc K q) (M := Tq S W q) (fun y => (f y : Tq S W q))
    hcont, fun y => ?_⟩
  have hw : (cfun (k := ℤ_[2]) (G := Gloc K q) (M := Tq S W q) (mkCochain (k := ℤ_[2])
      (G := Gloc K q) (M := Tq S W q) (fun y => (f y : Tq S W q)) hcont) y : Tq S W q) = f y :=
    rfl
  rw [hw]
  exact (hf y).symm

end Div

end ZInQ.Contrib.OneProof.Ms3StageInverseChain
