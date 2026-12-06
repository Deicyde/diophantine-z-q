import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.R10Inputs

/-!
# Rank 10: the shared headline-instantiated inputs (both address-`0` branches)
`R10HeadlineInputs ℓ k`: full torsion, Kummer perfectness, division towers, finiteness and a
conjugation at `placesTwoN` over `K = ℚ(√k)` (`quadField (sqrtQbar k)`); `r10HeadlineInputs`: from
the level fact, `k < 0`, `N ≠ 0`, the book and the Selmer corank (dimensions: `dims hE hP`).
Kinds: definitions.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.R10Inputs

open NumberField ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.RC.CoefModules (FullTorsion ActualConj)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmerW (sqrtQbar)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerPerfect)
open scoped Classical

/-- **The shared inputs at `placesTwoN`** (at `K = ℚ(√k)` by the producer). Definition (data). -/
structure R10HeadlineInputs (ℓ : ℕ) [(Ecurve ℓ).IsElliptic] (K : Type) [Field K] [NumberField K] where
  hFull : ∀ n : ℕ, FullTorsion K (placesTwoN K ℓ) ((Ecurve ℓ).baseChange K) (2 ^ n)
  hP : KummerPerfect (placesTwoN K ℓ) ((Ecurve ℓ).baseChange K) hFull
  hdiv : CalPoint.GlobalDivisionTowers (placesTwoN K ℓ) ((Ecurve ℓ).baseChange K)
  hSfin : (placesTwoN K ℓ).Finite
  Cc : ActualConj K (placesTwoN K ℓ)
  hκ : Cc.κ ≠ RingEquiv.refl K

/-- **The shared inputs** (`h3l` from the headline's `Ms71Final.Conj.producer_hNNB hM ℓ hadm`).
Definition. -/
def r10HeadlineInputs {ℓ : ℕ} [hE : (Ecurve ℓ).IsElliptic]
    (h3l : ∀ q, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ)) (hℓ : 0 < ℓ) {k : ℤ} (hk : k < 0)
    (hN : newformLevel (Ecurve ℓ) ≠ 0) (B : CalibrationBookProps) (hSel : SelmerCorankOneOverK ℓ k) :
    R10HeadlineInputs ℓ (quadField (sqrtQbar k)) :=
  have hS := ZInQ.Contrib.OneProof.Ms3Eq35.placesTwoN_finite (quadField (sqrtQbar k)) hN
  have hP := kummerPerfect hE h3l hℓ hk (GenuineSelmerW.quadFieldEquiv hk (GenuineSelmerW.sqrtQbar_sq k)
    (GenuineSelmerW.sqrtK_sq_alg k)) hS (hasFull h3l hℓ).full B hSel
  have := ZInQ.Contrib.CloudB3E1RingClass.isTotallyComplex_quadField_of_neg (GenuineSelmerW.sqrtQbar_sq k)
    (by exact_mod_cast hk)
  have h2 := ZInQ.Contrib.CloudB3E1RingClass.finrank_quadField_of_neg (GenuineSelmerW.sqrtQbar_sq k)
    (by exact_mod_cast hk)
  { hFull := (hasFull h3l hℓ).full, hP := hP, hdiv := hdiv h3l hℓ, hSfin := hS
    Cc := (exists_conj h2).choose, hκ := (exists_conj h2).choose_spec }

end ZInQ.Contrib.OneProof.Ms7Mx.E3.R10Inputs
