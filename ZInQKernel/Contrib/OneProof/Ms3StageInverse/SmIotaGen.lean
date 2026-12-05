import ZInQKernel.Contrib.OneProof.Ms3StageInverse.SmIotaSt
import ZInQKernel.Contrib.OneProof.Ms3StageInverse.Reduction
import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.Genuine

/-!
# si · `sm_ι_factor`: the stage inverse input for E4's genuine stage maps

`si_genuine`: `StageInverseInput hP (genuineStageMaps Q hh hSupp hleaf)` is inhabited, by
`nonempty_stageInverseInput` with `μₛ = (r(r+1−a_r))² · μ_c²` and `B = 20c + 20v`, where
`μ_c ∣ 2^v`. The stage hypothesis `hsw` is the per-stage switch data of the moving prime; it is an
explicit stage hypothesis, to be discharged from the address package at the headline's `S` (an
assembly item, integrator ruling).

* `exists_dvd_two_pow` (PROVED): a nonzero 2-adic integer divides a power of `2`;
* **`si_genuine`** (PROVED).

Kinds: PROVED. No new counted input: `h788`, `h28`, `hI` are counted; `hT` is main's proved
`frobeniusTrace_proved (Ecurve ℓ)`; `htb` is `(Ψ.r_trace s).2.2.2` at the headline.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota

open NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 Rz)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (GenuineStageSTURS)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect StageInverseInput)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (StageKummerSupport ChainKummerUnramified genuineStageMaps
  kummerPkInput_of chainInput_of)
open ZInQ.Contrib.OneProof.Ms3StageInverseChain (chainMu)

/-- **A nonzero `2`-adic integer divides a power of `2`.** PROVED. -/
theorem exists_dvd_two_pow (y : ℤ_[2]) (hy : y ≠ 0) : ∃ v : ℕ, y ∣ 2 ^ v := by
  refine ⟨y.valuation, ((PadicInt.unitCoeff hy)⁻¹ : ℤ_[2]ˣ), ?_⟩
  have h := PadicInt.unitCoeff_spec hy
  push_cast at h
  calc (2 : ℤ_[2]) ^ y.valuation
      = ((PadicInt.unitCoeff hy)⁻¹ : ℤ_[2]ˣ) * ((PadicInt.unitCoeff hy : ℤ_[2]) * 2 ^ y.valuation) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = y * ((PadicInt.unitCoeff hy)⁻¹ : ℤ_[2]ˣ) := by rw [← h, mul_comm]

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ Filter.cofinite} {G : Set ℕ}
  {HC : ∀ s, s ∈ G → StageClassesAtS P s} [(curveOver ℓ C.K).IsElliptic]
  {S : Set (HeightOneSpectrum (𝓞 C.K))}
  {hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n)}

/-- **The stage inverse input for E4's genuine stage maps** (tex 5315–5353). PROVED from the
counted `h788`, `h28`, `hI`, the proved `hT` (main's `frobeniusTrace_proved`), the trace
tie-break `htb`, `μ_c ≠ 0` and the per-stage switch
data `hsw` of the moving prime `r s` (places `w`, `w̄` above it, `S′ = P.S s`, with
`S′ ∖ S = {w, w̄}`, the split pair, `FrobQFixes`, good reduction, and the placement facts). -/
theorem si_genuine (Q : GenuineStageSTURS P h28 hI hInj U hU G HC)
    (hP : KummerPerfect S (curveOver ℓ C.K) hFull) (hh : Fam.h x = 1)
    (hSupp : StageKummerSupport P S G) (hleaf : ChainKummerUnramified P hFull)
    [∀ s, Fintype (Places C.K (P.S₀ s))] [Fintype P.ι]
    (h788 : NekovarProp788ii C.K) (hcm : IsTotallyComplex C.K) (hSfin : S.Finite)
    (habove : ∀ v : HeightOneSpectrum (𝓞 C.K), 2 ∈ v.asIdeal → v ∈ S)
    (hS' : ∀ s, (P.S s).Finite) (hT : ZInQ.Manuscript.RC.TateWiring.FrobeniusTrace (Ecurve ℓ))
    (r : ℕ → ℕ) (hr : ∀ s, (r s).Prime) (hr2 : ∀ s, r s ≠ 2) (c : ℕ)
    (htb : ∀ s, ¬ (2 : ℤ) ^ (c + 1) ∣ 1 - (apE ℓ (r s) : ℤ) + (r s : ℤ))
    (hμc : ∀ j, chainMu P S j ≠ 0)
    (hsw : ∀ n (hs : n + 1 ∈ G), ∃ (w wb : Places C.K (P.S (n + 1))) (_ : w.1 ∉ S)
      (_ : wb.1 ∉ S) (Cc : ActualConj C.K S),
      (∀ q : NewPlaces C.K S (P.S (n + 1)), q.1 = w.1 ∨ q.1 = wb.1) ∧ w.1 ≠ wb.1 ∧
      FrobQFixes C (r (n + 1)) ∧ SplitPair Cc.κ (r (n + 1)) w.1 wb.1 ∧
      ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) (r (n + 1)) ∧
      (∀ v₀ : Places C.K (P.S₀ (n + 1)), v₀.1 ∈ S → v₀.1 ∈ P.Pk) ∧
      Function.Bijective (srcIdx P n (hSupp (n + 1) hs).2.2)) :
    Nonempty (StageInverseInput hP (genuineStageMaps Q hh hSupp hleaf)) := by
  obtain ⟨v, hv⟩ := exists_dvd_two_pow (∏ j : P.ι × Bool, chainMu P S j)
    (Finset.prod_ne_zero_iff.mpr fun j _ => hμc j)
  refine nonempty_stageInverseInput hP _
    (fun s _ => ((((r s : ℤ) : ℤ_[2]) * (((r s : ℤ) : ℤ_[2]) + 1 - ((apE ℓ (r s) : ℤ) : ℤ_[2]))) *
      (((r s : ℤ) : ℤ_[2]) * (((r s : ℤ) : ℤ_[2]) + 1 - ((apE ℓ (r s) : ℤ) : ℤ_[2])))) *
      ((∏ j : P.ι × Bool, chainMu P S j) * ∏ j : P.ι × Bool, chainMu P S j))
    (20 * c + 20 * v) (Filter.Eventually.of_forall fun s _ => ?_) ?_
  · rw [mul_pow, pow_add]
    refine mul_dvd_mul (diskBound_pow_dvd ((Int.odd_coe_nat _).mpr
      ((hr s).odd_of_ne_two (hr2 s))) (htb s)) ?_
    have e : ((2 : ℤ_[2]) ^ v * 2 ^ v) ^ 10 = 2 ^ (20 * v) := by
      rw [← pow_add, ← pow_mul]
      congr 1
      ring
    exact (pow_dvd_pow_of_dvd (mul_dvd_mul hv hv) 10).trans (dvd_of_eq e)
  · filter_upwards [hU (Set.finite_singleton 0).compl_mem_cofinite] with s hs0 hs
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hs0
    obtain ⟨w, wb, hw, hwb, Cc, hpair, hne, hfix, hspl, hgood, hSPk, hsrc⟩ := hsw n hs
    have h := stage_gLamQI P hFull n hh (hSupp _ hs).2.1 (hSupp _ hs).2.2 (hSupp _ hs).1
      (kummerPkInput_of hh n) (chainInput_of hh n (hSupp _ hs).2.1 (hSupp _ hs).2.2 hleaf) h788
      hcm hSfin habove (hS' (n + 1)) w wb hw hwb hpair hne h28 hI Cc (hr (n + 1)) (hr2 (n + 1))
      hfix hspl hT hgood hSPk hleaf hsrc
    have ha : fib0 (n + 1) (stageC (n + 1) ((apE ℓ (r (n + 1)) : ℤ) : ℤ_[2])) =
        algebraMap ℤ_[2] (Rz (n + 1)) ((apE ℓ (r (n + 1)) : ℤ) : ℤ_[2]) :=
      ZInQ.Contrib.OneProof.Ms7Mx.E4.fib0_algebraMap (n + 1) _
    rw [ha] at h
    have e : algebraMap ℤ_[2] (Rz (n + 1))
        ((((r (n + 1) : ℤ) : ℤ_[2]) * (((r (n + 1) : ℤ) : ℤ_[2]) + 1 -
          ((apE ℓ (r (n + 1)) : ℤ) : ℤ_[2]))) *
          (((r (n + 1) : ℤ) : ℤ_[2]) * (((r (n + 1) : ℤ) : ℤ_[2]) + 1 -
            ((apE ℓ (r (n + 1)) : ℤ) : ℤ_[2]))) *
          ((∏ j : P.ι × Bool, chainMu P S j) * ∏ j : P.ι × Bool, chainMu P S j)) =
        (((r (n + 1) : ℕ) : Rz (n + 1)) * (((r (n + 1) : ℕ) : Rz (n + 1)) + 1 -
          algebraMap ℤ_[2] (Rz (n + 1)) ((apE ℓ (r (n + 1)) : ℤ) : ℤ_[2]))) *
          (((r (n + 1) : ℕ) : Rz (n + 1)) * (((r (n + 1) : ℕ) : Rz (n + 1)) + 1 -
            algebraMap ℤ_[2] (Rz (n + 1)) ((apE ℓ (r (n + 1)) : ℤ) : ℤ_[2]))) *
          ((∏ j : P.ι × Bool, algebraMap ℤ_[2] (Rz (n + 1)) (chainMu P S j)) *
            ∏ j : P.ι × Bool, algebraMap ℤ_[2] (Rz (n + 1)) (chainMu P S j)) := by
      simp only [map_mul, map_sub, map_add, map_one, map_intCast, map_natCast, map_prod,
        Int.cast_natCast]
    rw [← e] at h
    have e2 : (genuineStageMaps Q hh hSupp hleaf).ι (n + 1) hs =
        iE4 P hFull n hh (hSupp _ hs).2.1 (hSupp _ hs).2.2 (hSupp _ hs).1 (kummerPkInput_of hh n)
          (chainInput_of hh n (hSupp _ hs).2.1 (hSupp _ hs).2.2 hleaf) := rfl
    rw [e2]
    exact h.mono (Set.subset_univ _)

end ZInQ.Contrib.OneProof.Ms3StageInverse.SmIota
