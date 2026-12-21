import ZInQKernel.Contrib.OneProof.Ms3StageInverse.OldCondPkCoef
import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.Coef

/-!
# The stage module on the fibre `t = 0`

Manuscript `diophantine_zq.tex`, (5.7c) (tex 5315–5335): on the fibre `t = 0` the stage module
`M_s = A_s ⊗ E[2^s]` becomes `ℤ/2^s ⊗ E[2^s]`, with the twist trivial at `h_x = 1`.

* **`fibreLevEquiv`** (definition): `Rz s ⊗[A_s] M_s ≃ CoefMod (Rz s) 1 (Lev s)`, the composite of
  the base change of `stageTensorEquiv`, the cancellation `Rz s ⊗[A_s] (A_s ⊗ Lev) ≃ Rz s ⊗ Lev`,
  and `CoefMod.equiv`.
* `fibreLevEquiv_tmul` (PROVED): `b ⊗ (stageTensorEquiv (a ⊗ ℓ)) ↦ (b · fib0 a) ⊗ ℓ`.
* `fib0_alphaF` (PROVED): at `h_x = 1` the stage character is `1` on the fibre `t = 0`.
* **`fibreLevEquiv_smul`** (PROVED): the fibre equivalence is Galois equivariant through the
  inflations `G_{K,S_s} → G_{K,S}` and `G_{K,S_s} → G_{K,S₀}`.

Kinds: definition and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.CoefModules (CoefMod)
open ZInQ.Manuscript.RC.LambdaCoef (Lev)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 Rz)
open scoped TensorProduct

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion C.K S
    ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (s : ℕ)

/-- **The stage module on the fibre `t = 0`**: `Rz s ⊗[A_s] M_s ≃ CoefMod (Rz s) 1 (Lev s)`.
Definition. -/
def fibreLevEquiv :
    letI := (fib0 s).toAlgebra
    Rz s ⊗[StageRing s] famM P s s ≃ₗ[Rz s]
      CoefMod (Rz s) (1 : ZInQ.Manuscript.RC.SelmerComplex.GKS C.K S →* (Rz s)ˣ)
        (Lev C.K S ((Ecurve ℓ).baseChange C.K) s) :=
  letI := (fib0 s).toAlgebra
  letI : @IsScalarTower ℤ (StageRing s) (Rz s) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun n => RingHom.congr_fun (Subsingleton.elim
      (algebraMap ℤ (Rz s)) ((algebraMap (StageRing s) (Rz s)).comp (algebraMap ℤ (StageRing s)))) n
  ((LinearEquiv.baseChange (StageRing s) (Rz s) _ _ (stageTensorEquiv P hFull s).symm).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ (StageRing s) (Rz s) (Rz s)
      (Lev C.K S ((Ecurve ℓ).baseChange C.K) s))).trans
    (CoefMod.equiv (Rz s) 1 (Lev C.K S ((Ecurve ℓ).baseChange C.K) s))

/-- The fibre equivalence on elementary tensors. PROVED. -/
theorem fibreLevEquiv_tmul (b : Rz s) (a : StageRing s)
    (l : Lev C.K S ((Ecurve ℓ).baseChange C.K) s) :
    letI := (fib0 s).toAlgebra
    fibreLevEquiv P hFull s (b ⊗ₜ[StageRing s] stageTensorEquiv P hFull s (a ⊗ₜ[ℤ] l)) =
      CoefMod.equiv (Rz s) 1 (Lev C.K S ((Ecurve ℓ).baseChange C.K) s)
        ((b * fib0 s a) ⊗ₜ[ℤ] l) := by
  let _ : Algebra (StageRing s) (Rz s) := (fib0 s).toAlgebra
  have _ : @IsScalarTower ℤ (StageRing s) (Rz s) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun n => RingHom.congr_fun (Subsingleton.elim
      (algebraMap ℤ (Rz s)) ((algebraMap (StageRing s) (Rz s)).comp (algebraMap ℤ (StageRing s)))) n
  change CoefMod.equiv (Rz s) 1 _ (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ
    (StageRing s) (Rz s) (Rz s) _ (LinearEquiv.baseChange (StageRing s) (Rz s) _ _
      (stageTensorEquiv P hFull s).symm (b ⊗ₜ[StageRing s] stageTensorEquiv P hFull s
        (a ⊗ₜ[ℤ] l)))) = _
  rw [LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply]
  refine congrArg (CoefMod.equiv (Rz s) 1 (Lev C.K S ((Ecurve ℓ).baseChange C.K) s))
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul ℤ (StageRing s) (Rz s) _ _ _).trans
      ?_)
  exact congrArg (· ⊗ₜ[ℤ] l) ((Algebra.smul_def a b).trans (mul_comm _ _))

omit [(Ecurve ℓ).IsElliptic] in
/-- **The stage character is trivial on the fibre `t = 0`** (at `h_x = 1`). PROVED. -/
theorem fib0_alphaF (hh : Fam.h x = 1)
    (g : ZInQ.Manuscript.RC.SelmerComplex.GKS C.K (P.S₀ s)) :
    fib0 s ((ZInQ.Manuscript.RC.Limits.stageEquiv s).symm
      (P.alphaF s s g : ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef s)) = 1 := by
  have h := ZInQ.Contrib.OneProof.Ms7Mx.E4.alphaF_sub_one P s hh g
  have h' : (P.alphaF s s g : ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef s) =
      1 + ZInQ.Manuscript.RC.HeegnerAlgebra.tA s * ∑ i ∈ Finset.range
        (Multiplicative.toAdd ((P.ξ s) g)).val,
          (1 + ZInQ.Manuscript.RC.HeegnerAlgebra.tA s) ^ i := by
    rw [← h]
    ring
  have ht : (ZInQ.Manuscript.RC.Limits.stageEquiv s).symm
      (ZInQ.Manuscript.RC.HeegnerAlgebra.tA s) = stageMk s PowerSeries.X := by
    rw [← ZInQ.Contrib.OneProof.Ms7Mx.E4.stageEquiv_t s, RingEquiv.symm_apply_apply]
  rw [h', map_add, map_one, map_mul, ht, map_add, map_one, map_mul,
    ZInQ.Contrib.OneProof.Ms7Mx.E4.fib0_t, zero_mul, add_zero]

/-- **The fibre equivalence is Galois equivariant** (through the inflations, at `h_x = 1`).
PROVED. -/
theorem fibreLevEquiv_smul (hh : Fam.h x = 1) (hSs : S ⊆ P.S s)
    (g : ZInQ.Manuscript.RC.SelmerComplex.GKS C.K (P.S s)) (b : Rz s) (m : famM P s s) :
    letI := (fib0 s).toAlgebra
    fibreLevEquiv P hFull s (b ⊗ₜ[StageRing s] (g • m)) =
      ZInQ.Manuscript.RC.SelmerComplex.inflMap C.K hSs g •
        fibreLevEquiv P hFull s (b ⊗ₜ[StageRing s] m) := by
  let _ : Algebra (StageRing s) (Rz s) := (fib0 s).toAlgebra
  obtain ⟨z, rfl⟩ := (stageTensorEquiv P hFull s).surjective m
  induction z using TensorProduct.inductionOn with
  | tmul a l =>
    have e1 : g • stageTensorEquiv P hFull s (a ⊗ₜ[ℤ] l) =
        stageTensorEquiv P hFull s (((ZInQ.Manuscript.RC.Limits.stageEquiv s).symm
          ((P.alphaF s s (ZInQ.Manuscript.RC.SelmerComplex.inflMap C.K
            (fun _ h => Or.inl h : P.S₀ s ⊆ P.S s) g) :
            ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef s) *
            ZInQ.Manuscript.RC.Limits.stageEquiv s a)) ⊗ₜ[ℤ]
          (ZInQ.Manuscript.RC.SelmerComplex.inflMap C.K hSs g • l)) := by
      change g • ZInQ.Contrib.OneProof.Ms7Mx.E4.famMk P s
          (ZInQ.Manuscript.RC.Limits.stageEquiv s a ⊗ₜ[ℤ]
            ZInQ.Contrib.OneProof.Ms7Mx.E4.stageTors P hFull s l) =
        ZInQ.Contrib.OneProof.Ms7Mx.E4.famMk P s
          (ZInQ.Manuscript.RC.Limits.stageEquiv s ((ZInQ.Manuscript.RC.Limits.stageEquiv s).symm
            ((P.alphaF s s (ZInQ.Manuscript.RC.SelmerComplex.inflMap C.K
              (fun _ h => Or.inl h : P.S₀ s ⊆ P.S s) g) :
              ZInQ.Manuscript.RC.HeegnerAlgebra.Acoef s) *
              ZInQ.Manuscript.RC.Limits.stageEquiv s a)) ⊗ₜ[ℤ]
            ZInQ.Contrib.OneProof.Ms7Mx.E4.stageTors P hFull s
              (ZInQ.Manuscript.RC.SelmerComplex.inflMap C.K hSs g • l))
      rw [ZInQ.Contrib.OneProof.Ms7Mx.E4.smul_famMk, RingEquiv.apply_symm_apply,
        ZInQ.Contrib.OneProof.Ms7Mx.E4.stageTors_infl]
      rfl
    rw [e1, fibreLevEquiv_tmul, fibreLevEquiv_tmul, CoefMod.smul_tmul]
    congr 2
    rw [map_mul, map_mul, RingEquiv.symm_apply_apply, fib0_alphaF P s hh, MonoidHom.one_apply,
      Units.val_one]
    ring
  | add z z' hz hz' =>
    rw [map_add, smul_add, TensorProduct.tmul_add, map_add, hz, hz', TensorProduct.tmul_add,
      map_add, smul_add]

end ZInQ.Contrib.OneProof.Ms3StageInverse
