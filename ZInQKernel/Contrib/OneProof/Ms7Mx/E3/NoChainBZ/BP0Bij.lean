import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0Cond
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BPMain

/-!
# Rank 10, `b′` at `P₀`: bijectivity of the old-condition map on the fibre (BP0Bij)

Manuscript `diophantine_zq.tex`, tex 3933–3938 (D3 on the fibre). At a staged presentation `P` of the
address `0`, the fibre of main's old-condition map `E4.oldCondMap` at a place above `2N` is bijective in
every degree: in degrees `0` and `1` this is main's `oldCondMap_bc_zero_bijective` /
`oldCondMap_bc_one_bijective` (rule-12 reuse), and outside them both sides vanish.

* `famCond_subsingleton` (PROVED): main's stage condition above `2N` vanishes outside degrees `0`, `1`;
* **`oldCondP_bc_bijective`** (PROVED): the export consumed by BP0Cond.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0

open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz)
open ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP (cocycleCondition_subsingleton bc_subsingleton
  tateKummer_subsingleton0 fibAlg0)

attribute [local instance] fibAlg0

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {Fam : Family}
  {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q} (P : StagedPresentation C D Fam 0 Ψ)
  (hFull : ∀ n : ℕ, FullTorsion C.K P.Pk ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (n : ℕ)

omit [(Ecurve ℓ).IsElliptic] in
open scoped Classical in
/-- The stage condition above `2N` vanishes outside the degrees `0` and `1`. PROVED. -/
theorem famCond_subsingleton [(Ecurve ℓ).IsElliptic] (v₀ : Places C.K (P.S₀ (n + 1)))
    (hv : v₀.1 ∈ P.Pk) (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    Subsingleton ((ZInQ.Contrib.OneProof.Ms7Mx.E4.famCond P n v₀).U.X i) := by
  unfold ZInQ.Contrib.OneProof.Ms7Mx.E4.famCond ZInQ.Contrib.CloudB3E2.NormCochain.condK
  split
  · exact cocycleCondition_subsingleton _ _ i h0 h1
  · contradiction

open scoped Classical in
/-- **The fibre of the old-condition map at a place above `2N` is bijective in every degree.**
PROVED. -/
theorem oldCondP_bc_bijective (hSs : P.Pk ⊆ P.S (n + 1)) (v₀ : Places C.K (P.S₀ (n + 1)))
    (hv : v₀.1 ∈ P.Pk) (i : ℤ) :
    Function.Bijective (((ZInQ.Contrib.OneProof.Ms7Mx.E4.oldCondMap P hFull n
      (ZInQ.Contrib.OneProof.Ms7Mx.E4.family_h_zero Fam) hSs (kummerPkInput_addr0 P hFull n)
        v₀).F.bc (ZInQ.Contrib.OneProof.Ms7Mx.E4.fib0_algebraMap (n + 1))
          (ZInQ.Contrib.OneProof.Ms7Mx.E4.fib0_t (n + 1))).f i i rfl) := by
  by_cases h0 : i = 0
  · subst h0
    exact ZInQ.Contrib.OneProof.Ms3StageInverse.oldCondMap_bc_zero_bijective P hFull n
      (ZInQ.Contrib.OneProof.Ms7Mx.E4.family_h_zero Fam) hSs (kummerPkInput_addr0 P hFull n) v₀ hv
  by_cases h1 : i = 1
  · subst h1
    exact ZInQ.Contrib.OneProof.Ms3StageInverse.oldCondMap_bc_one_bijective P hFull n
      (ZInQ.Contrib.OneProof.Ms7Mx.E4.family_h_zero Fam) hSs (kummerPkInput_addr0 P hFull n) v₀ hv
  have := tateKummer_subsingleton0 hFull v₀.1 i h0 h1
  have := famCond_subsingleton P n v₀ hv i h0 h1
  have := bc_subsingleton (Rz (n + 1))
    (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerCondition ((Ecurve ℓ).baseChange C.K)
      hFull v₀.1) i
  have := bc_subsingleton (Rz (n + 1)) (ZInQ.Contrib.OneProof.Ms7Mx.E4.famCond P n v₀).U i
  exact ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP.bijective_of_subsingleton _

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BP0
