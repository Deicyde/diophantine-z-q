import ZInQKernel.Contrib.OneProof.R10Stages.ChainP0
import ZInQKernel.Contrib.OneProof.Ms4Repair.CoreGaps
import ZInQKernel.Contrib.OneProof.Ms2Heegner.MovingPrimes
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_E9_MovingSplit

/-!
# Rank 10: the chain-branch stages at the produced address-`0` package (headline glue)

Manuscript `diophantine_zq.tex`, tex 2914–2921 (the moving primes and the anchored data), 3566,
3677 (the moving primes split), 3895–3925 (the stages of (4.5)), 4142–4194 (the chain address).

The inputs of `ChainP0.nonempty_stagesP0` at the produced address-`0` core
`A = Ms4Repair.addrCoreOf (hU := hU) I M cp emb κ print hcf hrk gap e`:

* `hcp`, `hemb`, `hκ` (`rfl`), `hpos := M.hpos`, `hd` (`thetaCond_zero`);
* **`coprime_newformLevel_kfin`** (PROVED): `N ⊥ |k|`, from the companion fact (the primes of
  `2N` are unit squares at `k`); **`newformLevel_pos_of_companion`** (PROVED): `0 < N` (from
  `N ⊥ |k|` and `k ≠ -1`);
* **`movingPrime_hr6`**, **`movingPrime_hrs`** (PROVED): the moving primes are outside `6 N D_K` and
  split in `K`, from `G.r_good`, `hrk` and the radicands of the stage inputs being `k` (`hD`);
* **`nonempty_stagesP0_produced`** (PROVED, rule 15): `∃ Pt, Nonempty (PackageStages45 A.pre.mats U Pt)`
  from the Gross orientation `hG` and `hD`; `stagesP0Produced` (definition) with the Kummer cycles
  `J` as input (BPK_P₀);
* **`inputsOver_coreCharKNB`** (PROVED): `hD` at the headline's core character.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.R10Stages.ChainP0Glue

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms4Repair (addrCoreOf)open ZInQ.Contrib.OneProof.MsHeegnerStages (PackageStages45)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)

attribute [local instance] Classical.propDecidable

/-! ### The companion facts -/

section Companion

variable {ℓ : ℕ} {D : RCData ℓ}

/-- **`N ⊥ |k|`** (the primes of `2N` are unit squares at `k`, hence prime to `k`). PROVED. -/
theorem coprime_newformLevel_kfin (hcf : CompanionFact D) :
    Nat.Coprime (newformLevel (Ecurve ℓ)) D.kfin.natAbs := by
  refine Nat.coprime_of_dvd fun p hp hpN hpk => ?_
  have hu := hcf.2.2.2.2.2.2.1 p hp (dvd_mul_of_dvd_right hpN 2)
  exact hu.1 (Int.natCast_dvd.mpr hpk)

/-- **`0 < N`** (from `N ⊥ |k|`, `k < 0` and `k ≠ -1`). PROVED. -/
theorem newformLevel_pos_of_companion (hcf : CompanionFact D) : 0 < newformLevel (Ecurve ℓ) := by
  rcases Nat.eq_zero_or_pos (newformLevel (Ecurve ℓ)) with h0 | hpos
  · have h := coprime_newformLevel_kfin hcf
    rw [h0, Nat.coprime_zero_left] at h
    exfalso
    have hk0 := hcf.1
    have hk1 := hcf.2.2.1
    omega
  · exact hpos

end Companion

/-! ### The moving primes -/

section Moving

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **The moving primes are outside `6 N D_K`** (tex 2920–2921), from `G.r_good`, `r ∤ k` and
`D_K = k`. PROVED. -/
theorem movingPrime_hr6 (hdisc : NumberField.discr C.K = D.kfin)
    (hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin) (t : ℕ) :
    ¬ G.r (t + 1) ∣ 6 * newformLevel (Ecurve ℓ) * (NumberField.discr C.K).natAbs := by
  intro hdvd
  obtain ⟨hp, h2, hgood, -, -⟩ := G.r_good (t + 1)
  have h3 := ZInQ.Contrib.OneProof.Ms2Heegner.ne_three_of_goodAt hgood
  rw [hdisc] at hdvd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h6N | hkd
  · rcases (Nat.Prime.dvd_mul hp).mp h6N with h6 | hN'
    · have h6' : G.r (t + 1) ∣ 2 * 3 := h6
      rcases (Nat.Prime.dvd_mul hp).mp h6' with h | h
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
    · exact G.r_not_twoN (t + 1) (hN'.trans (dvd_mul_left _ _))
  · exact hrk t (Int.natCast_dvd.mpr hkd)

/-- **The moving primes split in `K`**, `(D_K / r) = 1` (tex 3566, 3677), from the Frobenius of
`G.r_good` fixing `√D` with `D = k` (`hD`). PROVED. -/
theorem movingPrime_hrs (hdisc : NumberField.discr C.K = D.kfin)
    (hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin) (hD : ∀ i, (G.I i).D = (D.kfin : ℚ)) (t : ℕ) :
    jacobiSym (NumberField.discr C.K) (G.r (t + 1)) = 1 := by
  obtain ⟨hp, h2, -, -, g, hg, hfix⟩ := G.r_good (t + 1)
  rw [hdisc]
  have hsq : (G.I (t + 1)).sqrtD ^ 2 =
      algebraMap ℚ ZInQ.Manuscript.RC.PrintsArith.Qbar (D.kfin : ℚ) := by
    rw [(G.I (t + 1)).sqrtD_sq, hD]
  exact ZInQ.Contrib.OneProof.Ms2Heegner.jacobiSym_eq_one_of_frob hsq hp h2 (hrk t) hg hfix

end Moving

/-! ### At the produced package -/

section Produced

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {G : GenuineFamilyMovingCharacter C.K ℓ F.Q} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ Filter.cofinite}
  (I : PresentationInputs (D := D) (x := (0 : Addr F.b)) G) (M : ModelData I U)
  (cp : ZInQ.Contrib.CloudB3E2.NormCochain.CSTParam (Ecurve ℓ))
  (emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ)
  (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
  (print : ZInQ.Manuscript.RC.PrintsArith.CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K
    (ZInQ.Contrib.CloudB3E2.NormCochain.FullAnchor (Ecurve ℓ) C.K cp emb κ))
  (hcf : CompanionFact D) (hrk : ∀ t, ¬ (G.r (t + 1) : ℤ) ∣ D.kfin)
  (gap : ChainGap I h28 hI M cp emb κ print hcf hrk)
  (e : (Fin (M.r 0) ⊕ Unit) ⊕ Fin (M.r 2) ≃ Fin (M.r 1) ⊕ (Fin (M.r 3) ⊕ Unit))

include I hcf in
/-- `D_K = k` at the produced presentation. PROVED. -/
theorem discr_eq_kfin : NumberField.discr C.K = D.kfin :=
  discr_of_sqrt (stagedPresentationOf I).hr (stagedPresentationOf I).hgen hcf.1 hcf.2.1
    hcf.2.2.2.2.2.1

/-- **The chain-branch stages at the produced address-`0` package are non-vacuous** (rule 15:
the headline's chain packages, `unusedAt F 0 ≠ ∅`): from the Gross orientation and the radicands
of the stage inputs (`hD`); every other input of `ChainP0.nonempty_stagesP0` is PROVED here.
PROVED. -/
theorem nonempty_stagesP0_produced
    (hG : ZInQ.Contrib.OneProof.Ms2Heegner.GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ)
    (hD : ∀ i, (G.I i).D = (D.kfin : ℚ)) :
    ∃ Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point,
      Nonempty (PackageStages45 (addrCoreOf (hU := hU) I M cp emb κ print hcf hrk gap e).pre.mats U Pt) :=
  ChainP0.nonempty_stagesP0 (addrCoreOf (hU := hU) I M cp emb κ print hcf hrk gap e) cp emb κ
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hG
    (by rw [discr_eq_kfin I hcf]; exact coprime_newformLevel_kfin hcf)
    (newformLevel_pos_of_companion hcf) M.hpos
    (fun t _ => ZInQ.Contrib.OneProof.Ms2Heegner.thetaCond_zero F (G.r (t + 1)))
    (movingPrime_hr6 (discr_eq_kfin I hcf) hrk)
    (movingPrime_hrs (discr_eq_kfin I hcf) hrk hD)

/-- **One base point along `U` at the produced package** (from the Gross orientation). PROVED. -/
theorem exists_basePoint_produced
    (hG : ZInQ.Contrib.OneProof.Ms2Heegner.GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ) :
    ∃ Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point, ∀ᶠ s in (U : Filter ℕ),
      ∀ t (hs : t + 1 ∈ (addrCoreOf (hU := hU) I M cp emb κ print hcf hrk gap e).Gs), t + 1 = s →
        ZInQ.Contrib.OneProof.MsHeegnerStages.anchorBasePoint
          ((addrCoreOf (hU := hU) I M cp emb κ print hcf hrk gap e).I t hs).anchor = Pt :=
  ChainP0.exists_eventually_basePoint (addrCoreOf (hU := hU) I M cp emb κ print hcf hrk gap e) cp emb κ
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hG
    (by rw [discr_eq_kfin I hcf]; exact coprime_newformLevel_kfin hcf)
    (newformLevel_pos_of_companion hcf) M.hpos

/-- **The stage data at the produced package with the Kummer cycles `J` as input** (BPK_P₀), at the
base point `Pt` of `exists_basePoint_produced`. Definition. -/
def stagesP0Produced
    (hG : ZInQ.Contrib.OneProof.Ms2Heegner.GrossHeegnerOrbitOrientation C.K (Ecurve ℓ) cp emb κ)
    (hD : ∀ i, (G.I i).D = (D.kfin : ℚ))
    (J : ∀ t (hs : t + 1 ∈ (addrCoreOf (hU := hU) I M cp emb κ print hcf hrk gap e).Gs),
      ChainP0.ChainJ (addrCoreOf (hU := hU) I M cp emb κ print hcf hrk gap e)
        (exists_basePoint_produced (hU := hU) I M cp emb κ print hcf hrk gap e hG).choose t hs) :
    PackageStages45 (addrCoreOf (hU := hU) I M cp emb κ print hcf hrk gap e).pre.mats U
      (exists_basePoint_produced (hU := hU) I M cp emb κ print hcf hrk gap e hG).choose :=
  ChainP0.stagesP0 (addrCoreOf (hU := hU) I M cp emb κ print hcf hrk gap e)
    (exists_basePoint_produced (hU := hU) I M cp emb κ print hcf hrk gap e hG).choose
    (exists_basePoint_produced (hU := hU) I M cp emb κ print hcf hrk gap e hG).choose_spec
    (fun t hs => by
      rw [show ((addrCoreOf (hU := hU) I M cp emb κ print hcf hrk gap e).I t hs).d = G.r (t + 1) from
        ZInQ.Contrib.OneProof.Ms2Heegner.thetaCond_zero F (G.r (t + 1))]
      exact ZInQ.Contrib.OneProof.Ms3Coherence.admissible_of_anchor
        ((addrCoreOf (hU := hU) I M cp emb κ print hcf hrk gap e).I t hs).anchor (G.r_prime (t + 1))
        (movingPrime_hr6 (discr_eq_kfin I hcf) hrk t))
    (fun t hs => by
      rw [show ((addrCoreOf (hU := hU) I M cp emb κ print hcf hrk gap e).I t hs).d = G.r (t + 1) from
        ZInQ.Contrib.OneProof.Ms2Heegner.thetaCond_zero F (G.r (t + 1))]
      exact ZInQ.Contrib.OneProof.Ms3Coherence.split_of_anchor
        ((addrCoreOf (hU := hU) I M cp emb κ print hcf hrk gap e).I t hs).anchor
        (movingPrime_hrs (discr_eq_kfin I hcf) hrk hD t))
    M.hpos J

/-- Its multiplier is `L = 1`. PROVED (`rfl`). -/
theorem stagesP0Produced_L (hG hD J) :
    (stagesP0Produced (hU := hU) I M cp emb κ print hcf hrk gap e hG hD J).L = 1 := rfl

end Produced

/-! ### `hD` at the headline's core character -/

section Headline

open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (idxDataK coreCharKNB)
open ZInQ.Contrib.OneProof.Ms4Final (CharOverNB)
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)

/-- **The radicands of the headline's core character are `k`** (`CharOverNB`). PROVED. -/
theorem inputsOver_coreCharKNB {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger} {ℓ : ℕ} {h : ℤ}
    {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ} {F : Family}
    (hc : CharOverNB serre cmj hℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (i : ℕ) :
    ((coreCharKNB hc).I i).D = ((idxDataK D₀ kSel ℓ h).toRCData.kfin : ℚ) :=
  ((Classical.choose_spec hc).2 i).1

end Headline

end ZInQ.Contrib.OneProof.R10Stages.ChainP0Glue
