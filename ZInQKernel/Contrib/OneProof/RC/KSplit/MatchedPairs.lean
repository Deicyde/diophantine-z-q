import ZInQKernel.Contrib.OneProof.RC.KSplit.PairCoefficient
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_KSplit_PacketLB

/-!
# Arbitrarily large two-prime witnesses on the transported even source

In the local-block argument for Appendix G, keep the actual primes from the
trace match. The determinant correction needs ordinary integrality at the
singleton, not the failure of every seed. For a fixed companion, the pair
then reads one and the normalized central value gains exactly four in valuation.
The hypotheses on the source and the modular representations are explicit.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.KSplit

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open Finset AppE EvenReading AddressGenuine Wiring PrintsAnalytic O12Local
open O12Eisenstein ZInQ.Manuscript.RC.Even _root_.ZInQ.Manuscript.RC.KSplit KSplitSeed
open KsplitHpacket ZInQ.Manuscript.RC.CompanionUnit ZInQ.Manuscript.RC.KSplitSeedDischarge
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global

variable {ℓ : ℕ} {W : WData ℓ} {D : LabelData W}
variable {C : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable {G : GenuineEvenSourceNC C hk S} {O : Subring ℂ} {B p q : ℕ}

/-- As in `PacketCoreLBAtNC.hpacket`, but the companion prime must exceed an
arbitrary bound, and its precise squareclass is retained. -/
private theorem fresh_pair_trace [hp : Fact p.Prime] (Q : PacketCoreLBAtNC D G O B p)
    (hpM : p.Coprime D.m₂) (hkp : jacobiSym W.kfin p = 1) (b : ℕ) :
    ∃ (q : ℕ) (t : ℂ) (df : ℕ → ℂ) (δB δ1 δp : ℂ),
      b < q ∧ q.Prime ∧ q ≠ p ∧ q.Coprime D.m₂ ∧ jacobiSym W.kfin q = 1 ∧
      sqClassOf D.m₂ q = sqClassOf D.m₂ p ∧
      δB = δp ∧ δp ∈ O ∧ InTwoO O (δp - δ1) ∧
      DphiBlocks df (evenCoeffNC G) (fun n => G.P.η n) D.m₂ p δB δ1 δp ∧
      t = thetaMul (Hp (evenCoeffNC G) (fun n => G.P.η n) D.m₂ p) (p ^ 3) + df p ∧
      InTwoO O (t - thetaMul (Hp (evenCoeffNC G) (fun n => G.P.η n) D.m₂ p) (p ^ 2 * q)) := by
  have hp₂ : p ≠ 2 := by
    rintro rfl
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hpM) (dvd_trans (by decide : 2 ∣ 8) D.eight₂)
  let _ : CharZero Q.X.K := ⟨fun m n e => Nat.cast_injective (R := ℂ) (by
    simpa only [map_natCast] using congrArg Q.ι e)⟩
  let _ : NeZero Q.modulus := Q.modulus_ne
  obtain ⟨δB, δ1, δp, he, hO, hdiff, hdet⟩ :=
    dphiBlocks_of_characters Q.blocks O hp.out hp₂ Q.det Q.χ_mem
  have ht := congrArg Q.ι (trace_coeff_p_sq Q.A Q.LB hp.out.ne_zero Q.upAtOne Q.shift
    (fun v hv => Q.activeStable v hv) Q.old)
  rw [map_add] at ht
  have htr : traceFourier (p := p) Q.A Q.zeroIndex Q.ι Q.P.φ (p ^ 2) =
      thetaMul (Hp (evenCoeffNC G) (fun n => G.P.η n) D.m₂ p) (p ^ 3) +
        detFourier (p := p) Q.A Q.zeroIndex Q.ι Q.P.φ p := by
    unfold traceFourier detFourier
    rw [← fourier_F_of_blocks Q.blocks, coeffIndex_pos _ _ (pow_ne_zero 2 hp.out.ne_zero),
      coeffIndex_pos _ _ (pow_ne_zero 3 hp.out.ne_zero), coeffIndex_pos _ _ hp.out.ne_zero]
    exact ht
  have hφ : IsFrobAt Q.P.φ p := ⟨Q.P.Q, Q.P.maximal, Q.P.above, Q.P.frob⟩
  obtain ⟨q, hq, hqM, hout, hqp, hc, hkq, hm⟩ :=
    exists_fresh_trace_match D O hp.out hpM hkp hφ (Q.avoid ∪ Iic b) Q.E Q.finite
      (fun g => traceFourier (p := p) Q.A Q.zeroIndex Q.ι g (p ^ 2))
      (thetaMul (Hp (evenCoeffNC G) (fun n => G.P.η n) D.m₂ p)) Q.htr
      (fun r hr hrM hrout => Q.hhecke r hr hrM (fun ha => hrout (mem_union_left _ ha)))
  have hqgt : b < q := lt_of_not_ge fun h => hout (mem_union_right _ (mem_Iic.mpr h))
  exact ⟨q, _, _, δB, δ1, δp, hqgt, hq, hqp, hqM, hkq, hc, he, hO, hdiff, hdet, htr, hm⟩

/-- A failure at this particular pair, not at all nonempty sets, would force
its Fourier coefficient to be divisible by eight. -/
private theorem pair_reads_one (G : GenuineEvenSourceNC C hk S)
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
    (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (h8 : ¬ ∃ y ∈ coefO.toSubring, evenCoeffNC G (p * q) = 8 * y) :
    RevGen S G.r {p, q} = 1 := by
  apply zmod2_eq_one_of_ne_zero
  intro hz
  have hpr : ∀ r ∈ ({p, q} : Finset ℕ), r.Prime := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hp
    · exact hq
  have h := evenCoeff_factor_of_no_readingNC G coefO.toSubring coefO_odd_inv
    (hz_of_sourceONC G) hlow hpr hz
  have hn : p ∉ ({q} : Finset ℕ) := by simpa only [mem_singleton] using hne.symm
  apply h8
  simpa [card_insert_of_notMem hn, prod_insert hn, show (2 : ℂ) ^ 3 = 8 by norm_num] using h

/-- Existence of a matched pair of exact depth, with the first prime fixed. -/
private theorem pair_from_packet [hp : Fact p.Prime]
    (Q : PacketCoreLBAtNC D G coefO.toSubring B p)
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
    (hpS : p ∉ S) (hpM : p.Coprime D.m₂) (hkp : jacobiSym W.kfin p = 1)
    (h4 : (4 : ℤ) ∣ (p : ℤ) + 1 - apk W p) (h8 : ¬ (8 : ℤ) ∣ (p : ℤ) + 1 - apk W p)
    (hint : ∀ n, Hp (evenCoeffNC G) (fun n => G.P.η n) D.m₂ p n ∈ coefO) (b : ℕ) :
    ∃ q : ℕ, b < q ∧ q.Prime ∧ q ≠ p ∧ q.Coprime D.m₂ ∧ jacobiSym W.kfin q = 1 ∧
      sqClassOf D.m₂ q = sqClassOf D.m₂ p ∧ RevGen S G.r {p, q} = 1 ∧
      InTwoO coefO.toSubring (evenCoeffNC G (p * q) / 4 - G.P.η p) := by
  obtain ⟨q, t, df, δB, δ1, δp, hgt, hq, hne, hqM, hkq, hc, heq, hδ, hdiff, hdf, ht, hm⟩ :=
    fresh_pair_trace Q hpM hkp b
  have hp2 : p ≠ 2 := fun he => hpS (he ▸ MsKSplit.two_mem_supportNC G)
  have hpN : ¬ p ∣ G.P.N := fun hd => hpS (G.P.hNS p hp.out hd)
  have hN : G.P.N ≠ 0 := fun e => hpN (by rw [e]; exact dvd_zero _)
  obtain ⟨hη0, hηinv⟩ := dirichletValue_unit_of_coprime hN G.P.η
    (hp.out.coprime_iff_not_dvd.mpr hpN) coefO.toSubring (hηO_of_sourceONC G)
  have hflip : apk W p - p - 1 = -((p : ℤ) + 1 - apk W p) := by ring
  have hu := pair_coefficient_of_blocks (O := coefO.toSubring) (η := fun n : ℕ => G.P.η n)
    (p := p) (ap := apk W p) hp2 (by rwa [hflip, dvd_neg]) (by rwa [hflip, dvd_neg])
    (KSplitSeed.evenCoeff_shellNC (W := W) G hpS) (KSplitSeed.evenCoeff_oneNC G) rfl hpM
    (by simp) (hηO_of_sourceONC G) hηinv hη0 hq hne hint (b1_mem_of_lowerNC G hlow hp.out)
    hdf heq hδ hdiff ht hm
  refine ⟨q, hgt, hq, hne, hqM, hkq, hc, ?_, hu⟩
  exact pair_reads_one G hlow hp.out hq hne
    (not_eight_of_pair_congruence coefO_half_not_mem hη0 hηinv hu)

/-- Read both valuations on the original normalization, with no change of
companion or reference value. -/
private theorem valuations_of_pair (G : GenuineEvenSourceNC C hk S)
    (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) (hr : RevGen S G.r {p, q} = 1) :
    S0Filter S 1 (p * q) ∧ G.r (p * q) ≠ 0 ∧ padicValRat 2 (G.r (p * q)) = 2 ∧
    C.Lstar ((p : ℤ) * q * W.kfin) ≠ 0 ∧
    padicValRat 2 (C.Lstar ((p : ℤ) * q * W.kfin)) = 4 + padicValRat 2 (C.Lstar W.kfin) := by
  have hn : p ∉ ({q} : Finset ℕ) := by simpa only [mem_singleton] using hne.symm
  have hpr : ∀ r ∈ ({p, q} : Finset ℕ), r.Prime := by
    intro r hr'
    simp only [mem_insert, mem_singleton] at hr'
    rcases hr' with rfl | rfl
    · exact hp
    · exact hq
  have hv : S0Filter S 1 (p * q) ∧ G.r (p * q) ≠ 0 ∧ padicValRat 2 (G.r (p * q)) = 2 := by
    simpa [card_insert_of_notMem hn, prod_insert hn] using (revGen_eq_one_iff hpr).mp hr
  obtain ⟨hf, hr0, hr2⟩ := hv
  have he := (G.coeff_eq (p * q) hf).2
  rw [Nat.cast_mul] at he
  have hneq := pow_ne_zero 2 hr0
  rw [he, div_ne_zero_iff] at hneq
  have hval := congrArg (padicValRat 2) he
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValRat.pow, padicValRat.div hneq.1 hneq.2, hr2] at hval
  exact ⟨hf, hr0, hr2, hneq.1, by omega⟩

/-- Fix the even source before either bound is chosen. Arbitrarily large split
primes `p` have arbitrarily large matching split partners `q`. The pair reads
one, its rational coefficient has valuation two, and its central value is
nonzero with valuation exactly four above that of the fixed companion. -/
theorem exists_split_pairs_of_leaves (D : LabelData W) (G : GenuineEvenSourceNC C hk S)
    (hadm : Adm ℓ) (hfresh : FreshPrime W D)
    {C₀ : CentralNormalizationNC (Ecurve ℓ)} {Sold Tr : Finset ℕ} {hstar : ℤ}
    (A : SelectionNC C₀ Sold Tr hstar) (hkA : W.kfin = A.k)
    (hC : C.Lstar = C₀.Lstar) (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ S)
    (hSp : ∀ r ∈ S, r.Prime) (hM : ∀ r, r.Prime → (r ∣ D.m₂ ↔ r ∈ S))
    (h : ModularGaloisLeaves)
    (hgap : ∀ r : ℕ, r.Prime → r ∉ S → r.Coprime D.m₂ → jacobiSym W.kfin r = 1 →
      Nonempty (HalfIntegralBlocksNC G D.m₂ r)) (b : ℕ) :
    ∃ p : ℕ, b < p ∧ p.Prime ∧ p.Coprime D.m₂ ∧ jacobiSym W.kfin p = 1 ∧
      p % 4 = 1 ∧ jacobiSym (ℓ : ℤ) p = -1 ∧
      ∀ b' : ℕ, ∃ q : ℕ, b' < q ∧ p < q ∧ q.Prime ∧ q.Coprime D.m₂ ∧ jacobiSym W.kfin q = 1 ∧
        sqClassOf D.m₂ q = sqClassOf D.m₂ p ∧ RevGen S G.r {p, q} = 1 ∧
        InTwoO coefO.toSubring (evenCoeffNC G (p * q) / 4 - G.P.η p) ∧
        S0Filter S 1 (p * q) ∧ G.r (p * q) ≠ 0 ∧ padicValRat 2 (G.r (p * q)) = 2 ∧
        C.Lstar ((p : ℤ) * q * W.kfin) ≠ 0 ∧
        padicValRat 2 (C.Lstar ((p : ℤ) * q * W.kfin)) = 4 + padicValRat 2 (C.Lstar W.kfin) := by
  obtain ⟨r, hr, hrk, hrm⟩ := hfresh
  have hodd : Odd W.kfin := by
    rw [hkA, Int.odd_iff]
    have := A.modEight
    omega
  have hsf : Squarefree W.kfin := hkA.symm ▸ A.filter.2.1
  obtain ⟨p, hgt, hp, hp4, hpℓ, hkp, -, h4, h8⟩ :=
    exists_ksplit_prime_v2_eq_two hadm.1 hadm.2.1 hadm.2.2 hodd hsf hr hrk
      (D.not_dvd_two_mul hr hrm) (max b (S.sup id))
  have hpS : p ∉ S := fun hps => (not_le_of_gt ((le_max_right _ _).trans_lt hgt))
    (Finset.le_sup (f := id) hps)
  have hpM := hp.coprime_iff_not_dvd.mpr (fun hd => hpS ((hM p hp).mp hd))
  have : Fact p.Prime := ⟨hp⟩
  have hlow := hlow_of_selection_finalNC A hk hkA G hC hS
  obtain ⟨Q⟩ := packetCoresLBAt_of_leavesNC D G h hlow hSp hM hgap p hp hpS hpM hkp
  have hint := Hp_mem_of_sourceONC G hlow hSp hM (hap_of_labels D hM) p hp hpS
  refine ⟨p, (le_max_left _ _).trans_lt hgt, hp, hpM, hkp, hp4, hpℓ, fun b' => ?_⟩
  obtain ⟨q, hqgt, hq, hne, hqM, hkq, hc, hread, hu⟩ :=
    pair_from_packet Q hlow hpS hpM hkp h4 h8 hint (max b' p)
  exact ⟨q, (le_max_left _ _).trans_lt hqgt, (le_max_right _ _).trans_lt hqgt, hq, hqM,
    hkq, hc, hread, hu, valuations_of_pair (W := W) G hp hq hne hread⟩

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
