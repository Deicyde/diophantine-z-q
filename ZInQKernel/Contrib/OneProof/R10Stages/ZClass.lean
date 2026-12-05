import ZInQKernel.Contrib.OneProof.R10Stages.LocalFacts
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.UniformClass
import ZInQKernel.Contrib.OneProof.Ms3Coherence.TraceBridge

/-!
# The class of `z_s(0)` in the fibre `t = 0` of `C_∅`: the Kummer class of the weighted point

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-finite-heegner` for `I = ∅` (tex 2857–2880,
3293–3295: "the class is precisely the Kummer image of the `L`-multiplied weighted point"), at the
fibre `t = 0` of the no-chain complex `C_∅` (tex 3895–3925, 4150), for the actual class built from
any full anchor (`Ms7Mx.SlotView.zActOf`, in particular the printed datum, one datum per address).

The trace of the actual point of conductor `d` built from the anchor `hA` is the weighted point of
the split-norm stage of the SAME datum at `d` (`Ms3Coherence.actualTrace_heegnerActual_eq_gen`);
no orientation of another datum enters.

* `ncFibKummer` (definition): the Kummer map `E(K) → H¹(G_{K,S₀}, E[2^s])`;
* `ncPiU_reduces`, `ncActualPt_theta`, `ncFibPt_gOf` (PROVED): at `t = 0` and `h_x = 1` the
  character is trivial and the fibre of the global class is the coboundary of the weighted
  division point;
* **`ncCoherence`** (PROVED): the trace of `actualPtOf I hA` is `stageW hA hadm`;
* `ncFibTripleHom`, `ncFibTriple_fst` (definition, PROVED): the fibre triple `selBcEquiv (1 ⊗ z)`;
* **`ncFibCls_zActOf`** (PROVED): `cls(z_G) = δ(W)` for the fibre of `zActOf I hA`;
* **`ncFibCls_zsmul`** (PROVED): for the class `L • zActOf I hA`, `cls(z_G) = δ(L • W)`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.R10Stages

open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
  ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Contrib.OneProof.Ms2Heegner
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres famM0 famConds0 placeE famXE famEUE cx0 hwE
  NoChainE2Inputs id_units_injective0)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (actualPtOf gOf gE2Of zActOf hcopOf)
open ZInQ.Manuscript.RC.PrintsArith (HeegnerPointData)
open scoped Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {N : NoChainPres C D F x G.toFamily} {t : ℕ} (I : NoChainE2Inputs N t)

/-- **The Kummer map of the stage `t + 1`** `δ : E(K) → H¹(G_{K,S₀}, E[2^{t+1}]) ⊆ KumH1`,
`δ(P) = [g ↦ g Q − Q]`, `2^{t+1} Q = P`, with the division points of the stage's inputs
(tex 3912–3916). Kind: definition. -/
def ncFibKummer :
    ((Ecurve ℓ).baseChange C.K).toAffine.Point →+
      KumH1 (GKS C.K (N.S₀ (t + 1))) (PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
        (2 ^ (t + 1)) :=
  kummerMap (inclK ((Ecurve ℓ).baseChange C.K) (N.S₀ (t + 1))) (fun Pt =>
    exists_div_of_K ((Ecurve ℓ).baseChange C.K) (S0 := N.S₀ (t + 1)) (m := 2 ^ (t + 1))
      (pow_ne_zero _ two_ne_zero)
      (fun v hv => NoChainE2Inputs.htwo (N := N) (t := t) v
        (v.isPrime.mem_of_pow_mem _ (by exact_mod_cast hv))) I.hgood Pt)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The moving character reduces to `1` at `t = 0`**: `c0((1 + t)^{ξ_s}) = 1`. PROVED. -/
theorem ncPiU_reduces (N : NoChainPres C D F x G.toFamily) (s : ℕ) [NeZero s]
    (g : GKS C.K (N.S₀ s)) : c0 s (N.piU s g : Acoef s) = 1 := by
  change c0 s (N.ψf s s (N.ξ s g) : Acoef s) = 1
  rw [N.hψf s]
  change c0 s (((onePlusT s) ^ (Multiplicative.toAdd (N.ξ s g)).val : (Acoef s)ˣ) : Acoef s) = 1
  rw [Units.val_pow_eq_pow_val, map_pow, c0_onePlusT, one_pow]

omit [(Ecurve ℓ).IsElliptic] in
/-- **The transfer character of the actual points reduces to `1` at `t = 0`** for `h_x = 1`
(tex 2726, 2781–2783, 3203–3215, 3912–3916). PROVED. -/
theorem ncActualPt_theta (N : NoChainPres C D F x G.toFamily) (hh : F.h x = 1) (t : ℕ)
    (g : GKS C.K (N.S₀ (t + 1))) :
    ∃ δ₀, (alphaInfl (Δ := (Acoef (t + 1))ˣ) (Set.Subset.refl (N.S₀ (t + 1))) (N.sh (t + 1))
      (N.hs (t + 1)) (N.hs0 (t + 1)) (N.piU (t + 1)) g : MonoidAlgebra ℤ (Acoef (t + 1))ˣ) =
      MonoidAlgebra.of ℤ (Acoef (t + 1))ˣ δ₀ ∧
      c0 (t + 1) ((MonoidHom.id (Acoef (t + 1))ˣ) δ₀ : Acoef (t + 1)) = 1 := by
  refine ⟨N.piU (t + 1) (inflMap C.K (Set.Subset.refl (N.S₀ (t + 1))) g), ?_,
    ncPiU_reduces N (t + 1) _⟩
  have hq : quadChar (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1))
      (inflMap C.K (Set.Subset.refl (N.S₀ (t + 1))) g) = 1 :=
    quadChar_eq_one (N.sh (t + 1)) (by rw [N.hs (t + 1), hh]) (N.hs0 (t + 1)) _
  change ((intUnitsTo (MonoidAlgebra ℤ (Acoef (t + 1))ˣ) (quadChar (N.sh (t + 1)) (N.hs (t + 1))
    (N.hs0 (t + 1)) (inflMap C.K (Set.Subset.refl (N.S₀ (t + 1))) g)) *
    univChar (Acoef (t + 1))ˣ (N.piU (t + 1) (inflMap C.K (Set.Subset.refl (N.S₀ (t + 1))) g)) :
      (MonoidAlgebra ℤ (Acoef (t + 1))ˣ)ˣ) : MonoidAlgebra ℤ (Acoef (t + 1))ˣ) = _
  rw [hq, map_one, one_mul]
  rfl

variable {H : HeegnerPointData (Ecurve ℓ)}
  (hA : FullAnchor (Ecurve ℓ) C.K I.cp I.emb I.κ H)

/-- **The fibre `t = 0` of the global class of `zActOf I hA` is the Kummer cocycle of the
weighted division point** (tex 3203–3215, 3293–3295, 3912–3916). PROVED. -/
theorem ncFibPt_gOf (hh : F.h x = 1) (g : GKS C.K (N.S₀ (t + 1))) :
    ncFibPt N (t + 1) (gval (gOf I hA) (fun _ => g)) =
      g • actualFibW (MonoidHom.id (Acoef (t + 1))ˣ) (actualPtOf I hA) -
        actualFibW (MonoidHom.id (Acoef (t + 1))ˣ) (actualPtOf I hA) := by
  have h := actual_fibT_gx (h01 := Set.Subset.refl (N.S₀ (t + 1))) (MonoidHom.id _)
    (StageRing (t + 1)) (actualPtOf I hA) (ncActualPt_theta N hh t) (fun _ => g)
  rw [ZInQ.Manuscript.RC.Wiring.StageSupport.inflMap_refl_apply] at h
  unfold gOf gE2Of
  exact h

/-- **The coherence of the actual class with the split-norm stage of the same datum**
(tex 2914–2936, 3912–3916): the trace of the actual point of conductor `d` built from the anchor
`hA` is the weighted point `W = Tr_{F_d/K} y_d` of `H` at `d`. PROVED. -/
theorem ncCoherence (hadm : H.Admissible 1 I.d) :
    actualTrace (MonoidHom.id (Acoef (t + 1))ˣ) (actualPtOf I hA) =
      inclK ((Ecurve ℓ).baseChange C.K) (N.S₀ (t + 1)) (stageW hA hadm) := by
  unfold actualPtOf
  let mk := Ms3Coherence.actualTrace_heegnerActual_eq_gen (Δ := (Acoef (t + 1))ˣ) (Ecurve ℓ)
    (Set.Subset.refl (N.S₀ (t + 1))) (Set.Subset.refl (N.S₀ (t + 1))) (t + 1) (N.sh (t + 1))
    (N.hs (t + 1)) (N.hs0 (t + 1)) (HasFullTwoTorsion.full (t + 1)) (N.piU (t + 1))
    (MonoidHom.id _) (placesTwoN C.K ℓ)
  exact mk (id_units_injective0 (t + 1)) (N.psiTrivialU (t + 1))
    (placeE N (t + 1)) (MonoidHom.id _) hA (Set.Subset.refl (N.S₀ (t + 1))) I.d (hcopOf I hA)
    I.hSd (NoChainE2Inputs.hm (N := N) (t := t)) I.hgood I.hα (fun j => j.1.elim) hadm

variable (N) in
/-- **The fibre triple of a class of `C_∅`**: `selBcEquiv (1 ⊗ z)` (tex 3912–3916, 4447–4450).
Kind: definition. -/
def ncFibTripleHom (s : ℕ) : (cx0 N s).X 1 →+ selT (ncFibreData N s) 1 :=
  letI := (fib0 s).toAlgebra
  (selBcEquiv (Rz s) (ncSelData N s) 1).toLinearMap.toAddMonoidHom.comp
    (TensorProduct.mk (StageRing s) (Rz s) ((selCx (ncSelData N s)).X 1) 1).toAddMonoidHom

/-- **Its global component is `1 ⊗ z_G`**. PROVED. -/
theorem ncFibTriple_fst (s : ℕ) (z : (cx0 N s).X 1) :
    letI := (fib0 s).toAlgebra
    (ncFibTripleHom N s z).1 = (1 : Rz s) ⊗ₜ[StageRing s] z.1 := by
  let _ := (fib0 s).toAlgebra
  change (selBcEquiv (Rz s) (ncSelData N s) 1 ((1 : Rz s) ⊗ₜ[StageRing s] z)).1 = _
  erw [selBcEquiv_tmul]

/-- **`hzcls` for the actual class built from the anchor** (Proposition `ex:arith-finite-heegner`
for `I = ∅`, tex 2867–2868, 3293–3295, in the fibre `t = 0`): the class of the global component of
the fibre of `zActOf I hA` is the Kummer class of the weighted point of `H` at `d`. PROVED. -/
theorem ncFibCls_zActOf (hh : F.h x = 1) (hadm : H.Admissible 1 I.d) :
    ncFibCls N (t + 1) (ncFibTripleHom N (t + 1) (zActOf I hA)).1 =
      ncFibKummer I (stageW hA hadm) := by
  let _ := (fib0 (t + 1)).toAlgebra
  have h1 : ncFibCochain1 N (t + 1) (ncFibTripleHom N (t + 1) (zActOf I hA)).1 =
      cobHom (GKS C.K (N.S₀ (t + 1))) (PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
        (actualFibW (MonoidHom.id (Acoef (t + 1))ˣ) (actualPtOf I hA)) := by
    rw [ncFibTriple_fst]
    funext g
    erw [ncFibCochain1_tmul]
    rw [map_one, val_one_nsmul, cobHom_apply]
    exact ncFibPt_gOf I hA hh g
  change QuotientAddGroup.mk' _ (ncFibCochain1 N (t + 1)
    (ncFibTripleHom N (t + 1) (zActOf I hA)).1) = _
  rw [h1]
  symm
  exact kummerMap_eq _ _ _ _ ((actualFibW_nsmul _ _).trans (ncCoherence I hA hadm))

/-- **`hzcls` for the class `L • zActOf I hA`** (the classes `z = L · z_act` of the fixed
multiplier `L`, tex 3864–3866): `cls(z_G) = δ(L • W)`. PROVED. -/
theorem ncFibCls_zsmul (hh : F.h x = 1) (hadm : H.Admissible 1 I.d) (L : ℤ) :
    ncFibCls N (t + 1) (ncFibTripleHom N (t + 1) (L • zActOf I hA)).1 =
      ncFibKummer I (L • stageW hA hadm) := by
  rw [map_zsmul, Prod.smul_fst, map_zsmul, map_zsmul, ncFibCls_zActOf I hA hh hadm]

end ZInQ.Contrib.OneProof.R10Stages
