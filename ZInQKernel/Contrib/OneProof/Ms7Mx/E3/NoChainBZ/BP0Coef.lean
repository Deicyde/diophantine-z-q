import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0Sw

/-!
# The coefficient identification at a staged presentation

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5342), on the fibre `t = 0`, at a staged
presentation `P` with `h_x = 1`. It is the identification `ℤ/2^s ⊗_{A_s} M_s ≅ T/2^s` of the stage
coefficients `M_s = famM P s s` with the model coefficients `T/2^s`, built from main's chain-side
coefficient data (`E4.stageTors`, `E4.famMk`). It is equivariant for `G_{K,S(s)}` (acting on `T/2^s`
through the inflation from the Kummer support) and for the decomposition groups. On the 2-adic
coefficients it is the reduction `kummerRed`.

* `stageTensorEquivP`: `A_s ⊗_ℤ T/2^s ≃ M_s`, `A_s`-linear (definition).
* **`fibEP`** (definition), **`fibEP_smul`**, **`fibEP_smul_loc`**, **`fibEP_stageCoef`** (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef (Lev TateS projLev levTop continuousSMul_lev)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 Rz)
open ZInQ.Contrib.OneProof.Ms3StageInverseD1 (LevMod kummerRed)
open ZInQ.Contrib.OneProof.Ms3StageInverse.D3G (fibreLevEquivG fibreLevEquivG_tmul
  fibreLevEquivG_smul)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (stageTors stageTors_infl famMk smul_famM stageCoef)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP (fibAlg0)
open scoped PowerSeries.WithPiTopology

attribute [local instance] levTop continuousSMul_lev fibAlg0

section Coef

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {Fam : Family}
  {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q} (P : StagedPresentation C D Fam x Ψ)
  (hFull : ∀ n : ℕ, FullTorsion C.K P.Pk ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (s : ℕ)

/-- `A_s ⊗_ℤ E(K_{Pk})[2^s] ≃ A_s ⊗_ℤ E(K_{S₀(s)})[2^s]`. Definition. -/
def stageTensorEquivZP :
    StageRing s ⊗[ℤ] Lev C.K P.Pk ((Ecurve ℓ).baseChange C.K) s ≃ₗ[ℤ]
      Acoef s ⊗[ℤ] TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ) :=
  TensorProduct.congr (ZInQ.Manuscript.RC.Limits.stageEquiv s).toAddEquiv.toIntLinearEquiv
    (stageTors P hFull s).toIntLinearEquiv

/-- **`A_s ⊗_ℤ E(K_{Pk})[2^s] ≃ M_s`** at `P`, `A_s`-linear. Definition. -/
def stageTensorEquivP :
    StageRing s ⊗[ℤ] Lev C.K P.Pk ((Ecurve ℓ).baseChange C.K) s ≃ₗ[StageRing s] famM P s s where
  toFun z := famMk P s (stageTensorEquivZP P hFull s z)
  invFun m := (stageTensorEquivZP P hFull s).symm
    ((CoefMod.equiv (Acoef s) (P.alphaF s s) _).symm
      (show CoefMod (Acoef s) (P.alphaF s s)
        (TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)) from m))
  map_add' z z' := by
    change famMk P s (stageTensorEquivZP P hFull s (z + z')) =
      famMk P s (stageTensorEquivZP P hFull s z) + famMk P s (stageTensorEquivZP P hFull s z')
    rw [map_add]
    exact map_add (CoefMod.equiv (Acoef s) (P.alphaF s s) _) _ _
  map_smul' r z := by
    induction z using TensorProduct.inductionOn with
    | tmul a y =>
      rw [TensorProduct.smul_tmul', RingHom.id_apply, smul_famM]
      change famMk P s ((ZInQ.Manuscript.RC.Limits.stageEquiv s (r • a)) ⊗ₜ[ℤ]
          stageTors P hFull s y) =
        (ZInQ.Manuscript.RC.Limits.stageEquiv s r : Acoef s) •
          famMk P s ((ZInQ.Manuscript.RC.Limits.stageEquiv s a) ⊗ₜ[ℤ] stageTors P hFull s y)
      rw [smul_eq_mul, map_mul]
      exact (congrArg (famMk P s) (TensorProduct.smul_tmul' _ _ _).symm).trans
        (map_smul (CoefMod.equiv (Acoef s) (P.alphaF s s) _) _ _)
    | add z z' hz hz' =>
      rw [smul_add]
      change famMk P s (stageTensorEquivZP P hFull s (r • z + r • z')) =
        r • famMk P s (stageTensorEquivZP P hFull s (z + z'))
      rw [map_add, map_add]
      refine (map_add (CoefMod.equiv (Acoef s) (P.alphaF s s) _) _ _).trans ?_
      refine Eq.trans ?_ (congrArg (r • ·)
        (map_add (CoefMod.equiv (Acoef s) (P.alphaF s s) _) _ _)).symm
      rw [smul_add]
      exact congrArg₂ (· + ·) hz hz'
  left_inv z := by
    change (stageTensorEquivZP P hFull s).symm
      ((CoefMod.equiv (Acoef s) (P.alphaF s s) _).symm
        ((CoefMod.equiv (Acoef s) (P.alphaF s s) _) (stageTensorEquivZP P hFull s z))) = z
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv m := by
    change (CoefMod.equiv (Acoef s) (P.alphaF s s) _)
      (stageTensorEquivZP P hFull s ((stageTensorEquivZP P hFull s).symm
        ((CoefMod.equiv (Acoef s) (P.alphaF s s) _).symm
          (show CoefMod (Acoef s) (P.alphaF s s)
            (TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)) from m)))) = m
    rw [LinearEquiv.apply_symm_apply]
    exact LinearEquiv.apply_symm_apply _ _

variable (hPk : P.Pk ⊆ P.S s)

/-- The stage character on `G_{K,S(s)}`, as a function into `A_s`. Definition. -/
def chiP (g : GKS C.K (P.S s)) : StageRing s :=
  (ZInQ.Manuscript.RC.Limits.stageEquiv s).symm
    ((P.alphaF s s (inflMap C.K (P.hS s) g) : (Acoef s)ˣ) : Acoef s)

include hPk in
/-- **The Galois action on `stageTensorEquivP`.** PROVED. -/
theorem stageTensorEquivP_smul (g : GKS C.K (P.S s)) (a : StageRing s)
    (l : Lev C.K P.Pk ((Ecurve ℓ).baseChange C.K) s) :
    g • stageTensorEquivP P hFull s (a ⊗ₜ[ℤ] l) =
      stageTensorEquivP P hFull s ((chiP P s g * a) ⊗ₜ[ℤ] (inflMap C.K hPk g • l)) := by
  change inflMap C.K (P.hS s) g •
      @id (CoefMod (Acoef s) (P.alphaF s s)
        (TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)))
        (famMk P s (ZInQ.Manuscript.RC.Limits.stageEquiv s a ⊗ₜ[ℤ] stageTors P hFull s l)) =
    famMk P s (ZInQ.Manuscript.RC.Limits.stageEquiv s (chiP P s g * a) ⊗ₜ[ℤ]
      stageTors P hFull s (inflMap C.K hPk g • l))
  rw [stageTors_infl P hFull s hPk g l, map_mul, chiP, RingEquiv.apply_symm_apply]
  exact CoefMod.smul_tmul (Acoef s) (P.alphaF s s) _ (inflMap C.K (P.hS s) g) _ _

omit [(Ecurve ℓ).IsElliptic] in
/-- The stage character is trivial on the fibre `t = 0` (for `h_x = 1`). PROVED. -/
theorem fib0_chiP (hh : Fam.h x = 1) (g : GKS C.K (P.S s)) : fib0 s (chiP P s g) = 1 :=
  ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP.fib0_alphaStage_of_one s (P.sh s) (P.hs s) (P.hs0 s)
    (by rw [hh]; push_cast; rfl) (P.ξ s) (P.ψf s s) (P.hψf s) (inflMap C.K (P.hS s) g)

/-- **The coefficient identification at `P`** `ℤ/2^s ⊗_{A_s} M_s ≅ T/2^s`. Definition. -/
def fibEP : Rz s ⊗[StageRing s] famM P s s ≃ₗ[Rz s]
    InflMod hPk (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) s) :=
  fibreLevEquivG s (stageTensorEquivP P hFull s)

/-- **`fibEP` is `G_{K,S(s)}`-equivariant.** PROVED. -/
theorem fibEP_smul (hh : Fam.h x = 1) (g : GKS C.K (P.S s)) (m : famM P s s) :
    fibEP P hFull s hPk (1 ⊗ₜ (g • m)) = g • fibEP P hFull s hPk (1 ⊗ₜ m) :=
  fibreLevEquivG_smul s (stageTensorEquivP P hFull s) hPk (chiP P s)
    (stageTensorEquivP_smul P hFull s hPk) (fib0_chiP P s hh) g 1 m

/-- **`fibEP` is equivariant for the decomposition groups.** PROVED. -/
theorem fibEP_smul_loc (hh : Fam.h x = 1) (w : Places C.K (P.S s)) (g : Gloc C.K w.1)
    (m : ResMod (locMap C.K (P.S s) w.1) (famM P s s)) :
    fibEP P hFull s hPk (1 ⊗ₜ (g • m)) =
      g • @id (ResMod (locMap C.K (P.S s) w.1)
        (InflMod hPk (LevMod C.K P.Pk ((Ecurve ℓ).baseChange C.K) s)))
        (fibEP P hFull s hPk (1 ⊗ₜ m)) :=
  fibEP_smul P hFull s hPk hh (locMap C.K (P.S s) w.1 g) m

/-- **On the 2-adic coefficients, `fibEP` is the reduction `kummerRed`.** PROVED. -/
theorem fibEP_stageCoef (y : TateS C.K P.Pk ((Ecurve ℓ).baseChange C.K)) :
    fibEP P hFull s hPk (1 ⊗ₜ stageCoef P hFull s y) = kummerRed s y := by
  have e : stageCoef P hFull s y = stageTensorEquivP P hFull s (1 ⊗ₜ projLev s y) := by
    change famMk P s (1 ⊗ₜ[ℤ] stageTors P hFull s (projLev s y)) =
      famMk P s (ZInQ.Manuscript.RC.Limits.stageEquiv s 1 ⊗ₜ[ℤ] stageTors P hFull s (projLev s y))
    rw [map_one]
  rw [e]
  refine (fibreLevEquivG_tmul s (stageTensorEquivP P hFull s) 1 1 _).trans ?_
  rw [map_one, mul_one]
  rfl

end Coef

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0
