import ZInQKernel.Contrib.OneProof.R10Stages.TwFibre
import ZInQKernel.Contrib.OneProof.R10Stages.ZClass
import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.TraceTwistStage

/-!
# The twisted class of the anchored actual class at a general address (no chain)

Manuscript `diophantine_zq.tex`, tex 2867–2868, 2914–2936, 3203–3215, 3289–3295, 3912–3916, at an
address with no unused prime (tex 4150) and any `h_x`, conductor `d = h r` with `h = c`.

The fibre `t = 0` of the global class of `zActOf I hA` is the `χ_h`-twisted Kummer cocycle of the
`χ`-weighted division point (`ncFibPt_gOfχ`); the `χ`-weighted trace of the actual point is
`ε • W^χ` read in `E(K_{S₀})`, `W^χ` the weighted point of G-E's twisted stage of the SAME datum and
`ε = χ_h(σ_r)` (`ncCoherenceχ`, via G-E's `incS_actualTraceχ_eq`, `inclPt_eps_W`). Hence
`cls^χ(z_G) = δ^χ(L • ε • W^χ)` for the class `L • zActOf I hA` (`ncFibClsχ_zsmul`). No
orientation input.

* `ncActualPt_thetaχ`, `ncFibPt_gOfχ` (PROVED);
* `ncIncS_actualTraceχ`, **`ncCoherenceχ`** (PROVED);
* `ncCondH`, `ncDivH` (PROVED): the conductor of `H_h` lies in `S₀`; division points of
  `E(H_h)` in `E(K_{S₀})`;
* **`ncFibClsχ_zActOf`**, **`ncFibClsχ_zsmul`** (PROVED).

Kinds: PROVED.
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
open ZInQ.Contrib.OneProof.Ms7Mx.GE
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Manuscript.RC.PrintsArith (HeegnerPointData Qbar)
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {N : NoChainPres C D F x G.toFamily} {t : ℕ} (I : NoChainE2Inputs N t)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The transfer character reduces to `χ_{h_x}` at `t = 0`** for every `h_x`: every value is
`χ(g) [δ₀]` with `c0(δ₀) = 1` (tex 2726, 2781–2783, 3203–3215, 3912–3916). PROVED. -/
theorem ncActualPt_thetaχ (N : NoChainPres C D F x G.toFamily) (t : ℕ)
    (g : GKS C.K (N.S₀ (t + 1))) :
    ∃ δ₀, (alphaInfl (Δ := (Acoef (t + 1))ˣ) (Set.Subset.refl (N.S₀ (t + 1))) (N.sh (t + 1))
      (N.hs (t + 1)) (N.hs0 (t + 1)) (N.piU (t + 1)) g : MonoidAlgebra ℤ (Acoef (t + 1))ˣ) =
      ((ncChi N (t + 1) g : ℤˣ) : ℤ) • MonoidAlgebra.of ℤ (Acoef (t + 1))ˣ δ₀ ∧
      c0 (t + 1) ((MonoidHom.id (Acoef (t + 1))ˣ) δ₀ : Acoef (t + 1)) = 1 := by
  refine ⟨N.piU (t + 1) (inflMap C.K (Set.Subset.refl (N.S₀ (t + 1))) g), ?_,
    ncPiU_reduces N (t + 1) _⟩
  change ((intUnitsTo (MonoidAlgebra ℤ (Acoef (t + 1))ˣ) (quadChar (N.sh (t + 1)) (N.hs (t + 1))
    (N.hs0 (t + 1)) (inflMap C.K (Set.Subset.refl (N.S₀ (t + 1))) g)) *
    univChar (Acoef (t + 1))ˣ (N.piU (t + 1) (inflMap C.K (Set.Subset.refl (N.S₀ (t + 1))) g)) :
      (MonoidAlgebra ℤ (Acoef (t + 1))ˣ)ˣ) : MonoidAlgebra ℤ (Acoef (t + 1))ˣ) = _
  rw [Units.val_mul, intUnitsTo_mul]
  rfl

variable {H : HeegnerPointData (Ecurve ℓ)}
  (hA : FullAnchor (Ecurve ℓ) C.K I.cp I.emb I.κ H)

/-- **The fibre `t = 0` of the global class of `zActOf I hA` is the `χ_h`-twisted Kummer cocycle
of the `χ`-weighted division point** (tex 3203–3215, 3289–3295, 3912–3916). PROVED. -/
theorem ncFibPt_gOfχ (g : GKS C.K (N.S₀ (t + 1))) :
    ncFibPt N (t + 1) (gval (gOf I hA) (fun _ => g)) =
      ((ncChi N (t + 1) g : ℤˣ) : ℤ) •
          (g • actualFibWχ (MonoidHom.id (Acoef (t + 1))ˣ) (ncChi N (t + 1)) (actualPtOf I hA)) -
        actualFibWχ (MonoidHom.id (Acoef (t + 1))ˣ) (ncChi N (t + 1)) (actualPtOf I hA) := by
  have h := actual_fibT_gxχ (h01 := Set.Subset.refl (N.S₀ (t + 1))) (MonoidHom.id _)
    (ncChi N (t + 1)) (StageRing (t + 1)) (actualPtOf I hA) (ncActualPt_thetaχ N t) (fun _ => g)
  rw [ZInQ.Manuscript.RC.Wiring.StageSupport.inflMap_refl_apply] at h
  unfold gOf gE2Of
  exact h

omit [(Ecurve ℓ).IsElliptic] in
/-- **The `χ`-weighted trace of an actual Heegner point of conductor `d = c r` of the no-chain
stage, read in `E(K̄)`** (the no-chain form of G-E's `incS_actualTraceχ_stage`). PROVED. -/
theorem ncIncS_actualTraceχ {cp : CSTParam (Ecurve ℓ)} {emb : Qbar →ₐ[ℚ] ℂ}
    {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure C.K} (hA : FullAnchor (Ecurve ℓ) C.K cp emb κ H)
    [((Ecurve ℓ).baseChange C.K).IsElliptic] (d : ℕ) [NeZero d]
    (hcop : Nat.Coprime d (H.N * H.DK.natAbs))
    (hSd : ∀ v : HeightOneSpectrum (𝓞 C.K), (d : 𝓞 C.K) ∈ v.asIdeal → v ∈ N.S₀ (t + 1))
    (hmS : ∀ v : HeightOneSpectrum (𝓞 C.K), ((2 ^ (t + 1) : ℕ) : 𝓞 C.K) ∈ v.asIdeal →
      v ∈ N.S₀ (t + 1))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 C.K), v ∉ N.S₀ (t + 1) →
      ZInQ.Manuscript.RC.DivisionPoints.HasGoodReductionAt ((Ecurve ℓ).baseChange C.K) v)
    (hα : fixH ((Set.Subset.refl (N.S₀ (t + 1))).trans (Set.Subset.refl (N.S₀ (t + 1))))
        (heegnerL d hSd) ≤
      (alphaInfl (Δ := (Acoef (t + 1))ˣ) (Set.Subset.refl (N.S₀ (t + 1))) (N.sh (t + 1))
        (N.hs (t + 1)) (N.hs0 (t + 1)) (N.piU (t + 1))).ker)
    {c r : ℕ} [NeZero c] [NeZero r] (hdr : d = c * r) (hadm : H.Admissible c r)
    {w : ringField C.K c} (hw : w ^ 2 = algebraMap C.K _ ((F.h x : ℤ) : C.K)) (hw0 : w ≠ 0) :
    incS (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K)
      (actualTraceχ (MonoidHom.id (Acoef (t + 1))ˣ) (ncChi N (t + 1))
        (heegnerActual (Δ := (Acoef (t + 1))ˣ) (Ecurve ℓ) (Set.Subset.refl (N.S₀ (t + 1)))
          (Set.Subset.refl (N.S₀ (t + 1))) (Set.Subset.refl (N.S₀ (t + 1))) (t + 1) (N.sh (t + 1))
          (N.hs (t + 1)) (N.hs0 (t + 1)) (HasFullTwoTorsion.full (t + 1)) (N.piU (t + 1))
          (MonoidHom.id _) (placesTwoN C.K ℓ) (id_units_injective0 (t + 1)) (N.psiTrivialU (t + 1))
          (placeE N (t + 1)) (Tp := ∅) hA (Set.Subset.refl (N.S₀ (t + 1))) d hcop hSd hmS hgood hα
          (fun j => j.1.elim))) =
      compQ (Ecurve ℓ) κ.toAlgHom (Point.map (W' := (Ecurve ℓ).toAffine)
        (embQ κ (stageFieldAt C.K c r))
        (∑ ρ, ((chiF r hw hw0 ρ : ℤˣ) : ℤ) • galAct (Ecurve ℓ) ρ (stageYhr hA c r hadm))) := by
  subst hdr
  let mk := incS_actualTraceχ_eq (Δ := (Acoef (t + 1))ˣ) (Ecurve ℓ)
    (Set.Subset.refl (N.S₀ (t + 1))) (Set.Subset.refl (N.S₀ (t + 1))) (t + 1) (N.sh (t + 1))
    (N.hs (t + 1)) (N.hs0 (t + 1)) (HasFullTwoTorsion.full (t + 1)) (N.piU (t + 1))
    (MonoidHom.id _) (placesTwoN C.K ℓ)
  exact mk (id_units_injective0 (t + 1)) (N.psiTrivialU (t + 1)) (placeE N (t + 1))
    (MonoidHom.id _) (ncChi N (t + 1)) (Tp := ∅) hA (Set.Subset.refl (N.S₀ (t + 1))) c r hcop
    hSd hmS hgood hα (fun j => j.1.elim) hadm hw hw0
    (fun δ => quadChar_eq_chiF κ (Set.Subset.refl (N.S₀ (t + 1)))
      ((Set.Subset.refl (N.S₀ (t + 1))).trans (Set.Subset.refl (N.S₀ (t + 1)))) c r hSd
      (N.sh (t + 1)) (N.hs (t + 1)) (N.hs0 (t + 1)) hw hw0 δ)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The conductor of `H_h` lies in the stage's support `S₀`** (from `d = h r`). PROVED. -/
theorem ncCondH {c r : ℕ} [NeZero c] [NeZero r] (hd : I.d = c * r) :
    ∀ v : HeightOneSpectrum (𝓞 C.K), v.asIdeal ∣ (CST.conductorOrder C.K c).conductor →
      v ∈ N.S₀ (t + 1) :=
  cond_primes c fun v hv => I.hSd v (by
    rw [hd, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hv)

/-- **The coherence of the anchored actual class with G-E's twisted stage of the same datum**
(tex 2914–2936, 3289–3295, 3912–3916): the `χ`-weighted trace of the actual point of conductor
`d = c r` is `ε • W^χ` read in `E(K_{S₀})`. PROVED. -/
theorem ncCoherenceχ [((Ecurve ℓ).baseChange C.K).IsElliptic] (hN : H.NormRelations)
    {c r : ℕ} [NeZero c] [NeZero r] (hd : I.d = c * r) (hadm : H.Admissible c r)
    (hspl : jacobiSym H.DK r = 1)
    {w : ringField C.K c} (hw : w ^ 2 = algebraMap C.K _ ((F.h x : ℤ) : C.K)) (hw0 : w ≠ 0) :
    actualTraceχ (MonoidHom.id (Acoef (t + 1))ˣ) (ncChi N (t + 1)) (actualPtOf I hA) =
      inclH (Ecurve ℓ) (N.S₀ (t + 1)) c (ncCondH I hd)
        (((epsAt hA hadm hspl hw hw0 : ℤˣ) : ℤ) • (twistedStageAt hN hA hadm hspl hw hw0).W) := by
  apply incS_injective (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K)
  rw [incS_inclH (Ecurve ℓ) (N.S₀ (t + 1)) c (ncCondH I hd) I.κ r,
    inclPt_eps_W hN hA hadm hspl hw hw0]
  exact ncIncS_actualTraceχ hA I.d (hcopOf I hA) I.hSd (NoChainE2Inputs.hm (N := N) (t := t))
    I.hgood I.hα hd hadm hw hw0

omit [(Ecurve ℓ).IsElliptic] in
/-- **Division points of `E(H_h)` in `E(K_{S₀})`** at the stage (as G-E's `hdivH_stage`). PROVED. -/
theorem ncDivH [((Ecurve ℓ).baseChange C.K).IsElliptic] {c r : ℕ} [NeZero c] [NeZero r]
    (hd : I.d = c * r) :
    ∀ X : ((Ecurve ℓ).baseChange (ringField C.K c)).toAffine.Point,
      ∃ Y : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K),
        ((2 ^ (t + 1) : ℕ) : ℤ) • Y = inclH (Ecurve ℓ) (N.S₀ (t + 1)) c (ncCondH I hd) X :=
  hdivH (Ecurve ℓ) (N.S₀ (t + 1)) c (ncCondH I hd) (Set.Subset.refl (N.S₀ (t + 1))) (ncCondH I hd)
    (pow_ne_zero _ two_ne_zero)
    (fun v hv => NoChainE2Inputs.htwo (N := N) (t := t) v
      (v.isPrime.mem_of_pow_mem _ (by exact_mod_cast hv))) I.hgood

/-- **`hzcls` at a general address for the anchored actual class** (tex 2867–2868, 3289–3295): the
twisted class of the global component of the fibre of `zActOf I hA` is the twisted Kummer class of
any point whose image is the `χ`-weighted trace. PROVED. -/
theorem ncFibClsχ_zActOf {Gp : Type} [AddCommGroup Gp]
    (incl : Gp →+ PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hdiv : ∀ X : Gp, ∃ Y : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K),
      ((2 ^ (t + 1) : ℕ) : ℤ) • Y = incl X) (Wpt : Gp)
    (hcoh : actualTraceχ (MonoidHom.id (Acoef (t + 1))ˣ) (ncChi N (t + 1)) (actualPtOf I hA) =
      incl Wpt) :
    ncFibClsχ N (t + 1) (ncFibTripleHom N (t + 1) (zActOf I hA)).1 = kummerMapχ incl hdiv Wpt := by
  let _ := (fib0 (t + 1)).toAlgebra
  have h1 : ncFibCochain1 N (t + 1) (ncFibTripleHom N (t + 1) (zActOf I hA)).1 =
      cobHomχ (GKS C.K (N.S₀ (t + 1))) (PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
        (ncChi N (t + 1))
        (actualFibWχ (MonoidHom.id (Acoef (t + 1))ˣ) (ncChi N (t + 1)) (actualPtOf I hA)) := by
    rw [ncFibTriple_fst]
    funext g
    erw [ncFibCochain1_tmul]
    rw [map_one, val_one_nsmul, cobHomχ_apply]
    exact ncFibPt_gOfχ I hA g
  change QuotientAddGroup.mk' _ (ncFibCochain1 N (t + 1)
    (ncFibTripleHom N (t + 1) (zActOf I hA)).1) = _
  rw [h1]
  symm
  exact kummerMapχ_eq _ _ Wpt _ ((actualFibWχ_nsmul _ _ _).trans hcoh)

/-- **`hzcls` at a general address for the class `L • zActOf I hA`**: `cls^χ(z_G) = δ^χ(L • W)`.
PROVED. -/
theorem ncFibClsχ_zsmul {Gp : Type} [AddCommGroup Gp]
    (incl : Gp →+ PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K))
    (hdiv : ∀ X : Gp, ∃ Y : PtS C.K (N.S₀ (t + 1)) ((Ecurve ℓ).baseChange C.K),
      ((2 ^ (t + 1) : ℕ) : ℤ) • Y = incl X) (Wpt : Gp)
    (hcoh : actualTraceχ (MonoidHom.id (Acoef (t + 1))ˣ) (ncChi N (t + 1)) (actualPtOf I hA) =
      incl Wpt) (L : ℤ) :
    ncFibClsχ N (t + 1) (ncFibTripleHom N (t + 1) (L • zActOf I hA)).1 =
      kummerMapχ incl hdiv (L • Wpt) := by
  rw [map_zsmul, Prod.smul_fst, map_zsmul, map_zsmul, ncFibClsχ_zActOf I hA incl hdiv Wpt hcoh]

end ZInQ.Contrib.OneProof.R10Stages
