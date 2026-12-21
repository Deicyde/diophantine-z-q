import ZInQKernel.Contrib.OneProof.Ms3StageInverseChain.ChainExact

/-!
# The key lemma at the chain places: unramified cocycles are Kummer cocycles up to coboundaries

At a place `q = P.pl j` of the chain, every continuous `1`-cocycle `G_{K_q} → T₂E` vanishing on
inertia lies in `Z_q ⊔ B¹`, the Kummer condition. The proof reduces it modulo `2^i`
(`i = v₂(μ_j)`, finite by `chainMu_ne_zero`), where it is a Kummer cocycle up to a coboundary
(the hypothesis `hLift`, discharged by `exists_kummer_lift` from the shared lemma of the local
cohomology lane), divides the difference by `2^i`, and kills the quotient with `μ_j`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverseChain

open TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralKummer
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (resUr)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (chnFrob chn_cocycle chn_inertia_tate chn_vanish
  TateKummerUnramifiedAt)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (basisK)

attribute [local instance] levTop

section Key

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n))

include hFull in
/-- **`μ_j` times an unramified cocycle is a coboundary**: for a continuous `1`-cocycle `u` vanishing
on inertia, `μ_j u(g) = g w − w` with `w = adj(F̃ − 1) u(F̃)`. PROVED. -/
theorem chainMu_smul_evAt_of_ur (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (u : contCochain ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1)
    (hdu : contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1 u = 0)
    (hI : ∀ σ : Gloc C.K (P.pl j), resUr C.K (P.pl j) σ = 1 →
      evAt S ((Ecurve ℓ).baseChange C.K) u σ = 0)
    (g : Gloc C.K (P.pl j)) :
    chainMu P S j • evAt S ((Ecurve ℓ).baseChange C.K) u g =
      g • adj2 (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)
          (evAt S ((Ecurve ℓ).baseChange C.K) u (chnFrob (P.pl j))) -
        adj2 (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)
          (evAt S ((Ecurve ℓ).baseChange C.K) u (chnFrob (P.pl j))) := by
  have : HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K) := ⟨hFull⟩
  obtain ⟨w, hw⟩ : ∃ w, adj2 (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)
      (evAt S ((Ecurve ℓ).baseChange C.K) u (chnFrob (P.pl j))) = w := ⟨_, rfl⟩
  have hFw : frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) w - w =
      chainMu P S j • evAt S ((Ecurve ℓ).baseChange C.K) u (chnFrob (P.pl j)) := by
    have h := apply_adj2 ((basisK S (Ecurve ℓ)).map (tqEquiv S ((Ecurve ℓ).baseChange C.K) (P.pl j)))
      (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)
      (evAt S ((Ecurve ℓ).baseChange C.K) u (chnFrob (P.pl j)))
    rw [hw, LinearMap.sub_apply, Module.End.one_apply] at h
    exact h
  rw [hw]
  have hcu : Continuous fun a : Gloc C.K (P.pl j) => evAt S ((Ecurve ℓ).baseChange C.K) u a :=
    (mem_contCochain.1 u.2).comp (continuous_pi fun _ => continuous_id)
  have : ContinuousSub (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) :=
    inferInstanceAs (ContinuousSub (TateS C.K S ((Ecurve ℓ).baseChange C.K)))
  refine sub_eq_zero.1 (cocycle_eq_zero_of_frob (P.pl j)
    (fun a => chainMu P S j • evAt S ((Ecurve ℓ).baseChange C.K) u a - (a • w - w))
    (((continuous_const_smul _).comp hcu).sub ((continuous_id.smul continuous_const).sub
      continuous_const)) ?_ ?_ ?_ g)
  · intro a b
    have hc : evAt S ((Ecurve ℓ).baseChange C.K) u (a * b) =
        a • evAt S ((Ecurve ℓ).baseChange C.K) u b + evAt S ((Ecurve ℓ).baseChange C.K) u a :=
      chn_cocycle u hdu a b
    rw [hc, smul_add, smul_sub, smul_sub, ← smul_comm a (chainMu P S j), mul_smul]
    abel
  · intro σ hσ
    have h1 : σ • w = w := chn_inertia_tate P hFull s hSs j σ hσ w
    rw [hI σ hσ, smul_zero, h1, sub_self, sub_zero]
  · rw [sub_eq_zero]
    exact hFw.symm

include hFull in
/-- **`μ_j` times an unramified cocycle is in `B¹`.** PROVED. -/
theorem chainMu_smul_mem_contB1 (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (u : contCochain ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1)
    (hdu : contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1 u = 0)
    (hI : ∀ σ : Gloc C.K (P.pl j), resUr C.K (P.pl j) σ = 1 →
      evAt S ((Ecurve ℓ).baseChange C.K) u σ = 0) :
    chainMu P S j • u ∈
      contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) := by
  refine ⟨constCochain (adj2 (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)
    (evAt S ((Ecurve ℓ).baseChange C.K) u (chnFrob (P.pl j)))), Subtype.ext (funext fun y => ?_)⟩
  have hy : y = fun _ => y 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  have h1 := cfun_contD_constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
    (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))
    (adj2 (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)
      (evAt S ((Ecurve ℓ).baseChange C.K) u (chnFrob (P.pl j)))) y
  refine h1.trans ?_
  have h2 := chainMu_smul_evAt_of_ur P hFull s hSs j u hdu hI (y 0)
  refine h2.symm.trans ?_
  show chainMu P S j • cfun u (fun _ => y 0) = chainMu P S j • cfun u y
  rw [← hy]

include hFull in
/-- `T₂E` (restricted to `G_{K_q}`) is torsion-free. PROVED. -/
theorem tq_eq_zero_of_smul (j : P.ι × Bool) {c : ℤ_[2]} (hc : c ≠ 0)
    {t : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)} (h : c • t = 0) : t = 0 := by
  have : HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K) := ⟨hFull⟩
  have : Module.Free ℤ_[2] (TateS C.K S ((Ecurve ℓ).baseChange C.K)) :=
    Module.Free.of_basis (basisK S (Ecurve ℓ))
  exact (smul_eq_zero (M := TateS C.K S ((Ecurve ℓ).baseChange C.K)).1 h).resolve_left hc

open scoped Classical in
include hFull in
/-- The difference of an unramified cocycle, a Kummer cocycle and a coboundary is a cocycle.
PROVED. -/
theorem contD_sub_kummer (j : P.ι × Bool)
    (u : contCochain ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1)
    (hdu : contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1 u = 0)
    (Q : (((Ecurve ℓ).baseChange C.K).baseChange ((P.pl j).adicCompletion C.K)).toAffine.Point)
    (e : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) :
    contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1
      (u - tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) Q -
        contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0
          (constCochain e)) = 0 := by
  have hκ : contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1
      (tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) Q) = 0 :=
    tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) _
      (Submodule.subset_span (Set.mem_range_self Q))
  have hu : u ∈ LinearMap.ker
      (contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1) :=
    LinearMap.mem_ker.2 hdu
  have hk : tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) Q ∈ LinearMap.ker
      (contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1) :=
    LinearMap.mem_ker.2 hκ
  have he : contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0
      (constCochain e) ∈ LinearMap.ker
      (contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1) :=
    LinearMap.mem_ker.2 (contD_contD 0 _)
  exact LinearMap.mem_ker.1 (Submodule.sub_mem _ (Submodule.sub_mem _ hu hk) he)

open scoped Classical in
include hFull in
/-- **KEY (from a level-`i` Kummer lift)**: a continuous `1`-cocycle `u : G_{K_q} → T₂E`
vanishing on inertia lies in the Kummer condition `Z_q ⊔ B¹`, provided that at the level
`i = v₂(μ_j)` it agrees with a `2`-adic Kummer cocycle up to a coboundary (`hLift`). PROVED. -/
theorem mem_kummer_sup_of_lift (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (hμ : chainMu P S j ≠ 0)
    (u : contCochain ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1)
    (hdu : contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1 u = 0)
    (hI : ∀ σ : Gloc C.K (P.pl j), resUr C.K (P.pl j) σ = 1 →
      evAt S ((Ecurve ℓ).baseChange C.K) u σ = 0)
    (hLift : ∃ (Q : (((Ecurve ℓ).baseChange C.K).baseChange
        ((P.pl j).adicCompletion C.K)).toAffine.Point)
        (e : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)), ∀ g : Gloc C.K (P.pl j),
        (projLev (chainMu P S j).valuation :
          TateS C.K S ((Ecurve ℓ).baseChange C.K) →+ Lev C.K S ((Ecurve ℓ).baseChange C.K) _)
          (evAt S ((Ecurve ℓ).baseChange C.K) u g -
            evAt S ((Ecurve ℓ).baseChange C.K)
              (tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) Q) g - (g • e - e)) = 0) :
    u ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
      contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) := by
  have hT : HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K) := ⟨hFull⟩
  have hfree : Module.Free ℤ_[2] (TateS C.K S ((Ecurve ℓ).baseChange C.K)) :=
    Module.Free.of_basis (basisK S (Ecurve ℓ))
  obtain ⟨Q, e, hQe⟩ := hLift
  have hκZ : tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) Q ∈
      tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) :=
    Submodule.subset_span ⟨Q, rfl⟩
  have heB : contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0
      (constCochain e) ∈
      contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) :=
    ⟨constCochain e, rfl⟩
  obtain ⟨w, hw⟩ := exists_two_pow_smul_cochain (P.pl j) (chainMu P S j).valuation
    (u - tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) Q -
      contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0
        (constCochain e)) (fun y => by
      have hy : y = fun _ => y 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
      have h := hQe (y 0)
      rw [hy]
      refine Eq.trans (congrArg _ ?_) h
      show cfun u _ - cfun (tateKummerCocycle _ hFull (P.pl j) Q) _ -
        cfun (contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0
          (constCochain e)) (fun _ => y 0) = _
      rw [cfun_contD_constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
        (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))])
  have hzw : u - tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) Q -
      contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0
        (constCochain e) = (2 : ℤ_[2]) ^ (chainMu P S j).valuation • w :=
    Subtype.ext (funext hw)
  have h2 : (2 : ℤ_[2]) ^ (chainMu P S j).valuation ≠ 0 := pow_ne_zero _ two_ne_zero
  have hwI : ∀ σ : Gloc C.K (P.pl j), resUr C.K (P.pl j) σ = 1 →
      evAt S ((Ecurve ℓ).baseChange C.K) w σ = 0 := fun σ hσ => by
    have h := (hw (fun _ => σ)).symm
    have hz : cfun (u - tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) Q -
        contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0
          (constCochain e)) (fun _ => σ) = 0 := by
      show cfun u _ - cfun (tateKummerCocycle _ hFull (P.pl j) Q) _ -
        cfun (contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0
          (constCochain e)) (fun _ => σ) = 0
      rw [cfun_contD_constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
        (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))]
      have h0 : cfun u (fun _ => σ) = 0 := hI σ hσ
      have h1 : cfun (tateKummerCocycle _ hFull (P.pl j) Q) (fun _ => σ) = 0 := hleaf Q σ hσ
      have h3 : σ • e = e := chn_inertia_tate P hFull s hSs j σ hσ e
      rw [h0, h1, h3]
      simp
    rw [hz] at h
    exact tq_eq_zero_of_smul P hFull j h2 h
  have hdw : contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1 w =
      0 := by
    have h := contD_sub_kummer P hFull j u hdu Q e
    rw [hzw, map_smul] at h
    refine Subtype.ext (funext fun y => ?_)
    have hy := congrFun (congrArg Subtype.val h) y
    exact tq_eq_zero_of_smul P hFull j h2 hy
  have hμw := chainMu_smul_mem_contB1 P hFull s hSs j w hdw hwI
  have hzB : (2 : ℤ_[2]) ^ (chainMu P S j).valuation • w ∈
      contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) := by
    have hspec := PadicInt.unitCoeff_spec hμ
    have : (2 : ℤ_[2]) ^ (chainMu P S j).valuation =
        ((PadicInt.unitCoeff hμ)⁻¹ : ℤ_[2]ˣ) * chainMu P S j := by
      calc (2 : ℤ_[2]) ^ (chainMu P S j).valuation =
          ((PadicInt.unitCoeff hμ)⁻¹ : ℤ_[2]ˣ) * ((PadicInt.unitCoeff hμ : ℤ_[2]) *
            ((2 : ℕ) : ℤ_[2]) ^ (chainMu P S j).valuation) := by
            rw [← mul_assoc, Units.inv_mul, one_mul, Nat.cast_ofNat]
        _ = _ := by rw [← hspec]
    rw [this, mul_smul]
    exact Submodule.smul_mem _ _ hμw
  have hu : u = tateKummerCocycle ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) Q +
      (contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 0
        (constCochain e) + (2 : ℤ_[2]) ^ (chainMu P S j).valuation • w) := by
    rw [← hzw]; abel
  rw [hu]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hκZ)
    (Submodule.mem_sup_right (Submodule.add_mem _ heB hzB))

end Key

end ZInQ.Contrib.OneProof.Ms3StageInverseChain
