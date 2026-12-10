import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BPKum
import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.OldConds

/-!
# Rank 10, no-chain `b′`: the old conditions and the maps into them

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3912–3938) and (5.7c) (tex 5315–5324), at a
no-chain presentation `N` of the address `0`, at the stage `n + 1`.

* `coefModTLoc0`: the local coefficient map on cochains, modulo `t`;
* `famCond0`, `famConds0_U`, `famConds0_i`, `famCond0_full`: the old condition at `v₀ ∈ S₀`
  (Kummer above `2N`, full elsewhere);
* **`oldCondMap0`**: the map of the old conditions at `v₀ ∈ S₀`, into the Kummer condition above
  `2N` (membership: `stageCoef0_kummer_mem`) and into the full condition elsewhere.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC53Assist.CentralKummer
  (tateKummerConditionι tateKummerZ tateKummerZ_cocycle tateKummerCocycle)
open ZInQ.Contrib.CloudB3E2.NormCochain (condK stageIsoA)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC.LambdaCoef (TateS)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres famM0 famConds0)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (ModTHom coefModT CondMapTo CondMapTo.dite CondMapTo.kummer
  CondMapTo.full coefCochain_span_sup_mem)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F 0 Ψ)
  {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (s : ℕ)

/-- **The local coefficient map on cochains, modulo `t`.** Definition. -/
def coefModTLoc0 (hS : S ⊆ N.S₀ s) (v : HeightOneSpectrum (𝓞 C.K)) :
    ModTHom (algebraMap ℤ_[2] (StageRing s)) (stageMk s PowerSeries.X)
      (natCx (contCochains ℤ_[2] (Gloc C.K v)
        (ResMod (locMap C.K S v) (TateS C.K S ((Ecurve ℓ).baseChange C.K)))))
      (natCx (contCochains (StageRing s) (Gloc C.K v)
        (ResMod (locMap C.K (N.S₀ s) v) (famM0 N s s)))) :=
  coefModT (algebraMap ℤ_[2] (StageRing s)) (ContinuousMonoidHom.id (Gloc C.K v))
    (stageCoefLoc0 N hFull s v) (continuous_stageCoefLoc0 N hFull s v)
    (stageCoefLoc0_defect N hFull s hS v)

open scoped PowerSeries.WithPiTopology in
/-- **The old condition of the stage `n + 1` at `v₀ ∈ S₀`**, read off `famConds0`. Definition. -/
def famCond0 (n : ℕ) (v₀ : Places C.K (N.S₀ (n + 1))) :
    CondAt C.K (N.S₀ (n + 1)) (StageRing (n + 1)) (famM0 N (n + 1) (n + 1)) v₀ :=
  letI := acoefTop (n + 1)
  haveI := acoefTop_discrete (n + 1)
  letI := stageIsoA (n + 1)
  condK (Set.Subset.refl (N.S₀ (n + 1))) ((Ecurve ℓ).baseChange C.K) (n + 1) (N.sh (n + 1))
    (N.hs (n + 1)) (N.hs0 (n + 1))
    (ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion.full (n + 1)) (N.ξ (n + 1))
    (N.ψf (n + 1) (n + 1)) (placesTwoN C.K ℓ) (N.hΨ (n + 1) (n + 1)) (StageRing (n + 1)) v₀

theorem famConds0_U (n : ℕ) (v₀ : Places C.K (N.S₀ (n + 1))) :
    (famConds0 N (n + 1) (n + 1)).U v₀ = (famCond0 N n v₀).U :=
  rfl

theorem famConds0_i (n : ℕ) (v₀ : Places C.K (N.S₀ (n + 1))) :
    (famConds0 N (n + 1) (n + 1)).i v₀ = (famCond0 N n v₀).i :=
  rfl

open scoped Classical in
/-- At an old place off `2N`, the old condition is the full one. PROVED. -/
theorem famCond0_full (n : ℕ) (v₀ : Places C.K (N.S₀ (n + 1)))
    (hP : v₀.1 ∉ placesTwoN C.K ℓ) :
    fullAt C.K (N.S₀ (n + 1)) (StageRing (n + 1)) (famM0 N (n + 1) (n + 1)) v₀ =
      famCond0 N n v₀ := by
  unfold famCond0 condK
  split
  · contradiction
  · rfl

open scoped Classical in
/-- **The map of the old conditions at `v₀ ∈ S₀`**: into the Kummer condition above `2N` (the
coefficient map is equivariant there and carries the `2`-adic Kummer cocycles into the stage's
Kummer condition) and into the full condition elsewhere. Definition. -/
def oldCondMap0 (n : ℕ) (hS : S ⊆ N.S₀ (n + 1)) (v₀ : Places C.K (N.S₀ (n + 1))) :
    CondMapTo (w := v₀) (algebraMap ℤ_[2] (StageRing (n + 1)))
      (stageMk (n + 1) PowerSeries.X)
      (tateKummerConditionι ((Ecurve ℓ).baseChange C.K) hFull v₀.1)
      (coefModTLoc0 N hFull (n + 1) hS v₀.1) (famCond0 N n v₀) :=
  CondMapTo.dite (w := v₀)
    (fun hP => CondMapTo.kummer (w := v₀) _ _ (ContinuousMonoidHom.id _)
      (stageCoefLoc0 N hFull (n + 1) v₀.1) (continuous_stageCoefLoc0 N hFull (n + 1) v₀.1)
      (stageCoefLoc0_defect N hFull (n + 1) hS v₀.1)
      (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull v₀.1)
      (tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull v₀.1) _ _ _ _
      (stageCoefLoc0_smul_two N hFull (n + 1) hS hP)
      (coefCochain_span_sup_mem (algebraMap ℤ_[2] (StageRing (n + 1)))
        (ContinuousMonoidHom.id (Gloc C.K v₀.1)) (stageCoefLoc0 N hFull (n + 1) v₀.1)
        (continuous_stageCoefLoc0 N hFull (n + 1) v₀.1) _
        (stageCoefLoc0_smul_two N hFull (n + 1) hS hP) _
        (by
          rintro _ ⟨Q, rfl⟩
          have := ZInQ.Manuscript.RC.KummerMaps.isElliptic_localTwist
            ((Ecurve ℓ).baseChange C.K)
            (ZInQ.Manuscript.RC.KummerMaps.ne_zero_of_sqrt (N.sh (n + 1)) (N.hs (n + 1))
              (N.hs0 (n + 1))) v₀.1
          exact stageCoef0_kummer_mem N (n + 1) hFull v₀.2 hP Q)))
    (fun _ => CondMapTo.full (w := v₀) _ _)

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP
