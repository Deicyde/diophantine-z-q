import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.KappaClass
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.NoChainBZ.BPK
import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreClass

/-!
# The tower's Kummer cocycle as a chain `J`-cycle input (generic glue)

Manuscript `diophantine_zq.tex`, the global Kummer class of a `2`-division tower (tex 4380–4410) as used
by the chain `J`-cycle (tex 4976–4993). Generic in the curve and the support.

* `exists_kx_divPoint` (PROVED): the tower point `Rt (t + 1)` is a `2^(t+1)`-th division point of `P`,
  and the level-`(t + 1)` component of `kx hR` at `g` is `g • Rt (t + 1) - Rt (t + 1)`. (The cocycle
  property is `NoChainBZ.kx_closed`, HkappaStages.)
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ

open IsDedekindDomain NumberField ZInQ.Manuscript.RC ZInQ.Manuscript.RC.CalPoint ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Manuscript.RC53Assist.CentralKummer ZInQ.Contrib.CloudB3E2.NormCochain
attribute [local instance] ptSAction

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
  {S : Set (HeightOneSpectrum (𝓞 K))} {W : WeierstrassCurve K} [W.IsElliptic]
  {hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)} {P : W.toAffine.Point}
  {Rt : ℕ → (W.baseChange (KS K S)).toAffine.Point} (hR : IsGlobalDivTower W P Rt)

/-- **A `2^(t+1)`-th division point whose Kummer cocycle is the level-`(t+1)` reduction of `kx hR`.**
PROVED. -/
theorem exists_kx_divPoint (t : ℕ) : ∃ Q : PtS K S W,
    ((2 ^ (t + 1) : ℕ) : ℤ) • Q = Ms2Heegner.inclK W S P ∧
    ∀ g : GKS K S, ((projLev (t + 1) (cfun (n := 1) (BP.selFst (kx (hFull := hFull) hR)) fun _ => g) :
      Lev K S W (t + 1)) : PtS K S W) = g • Q - Q := by
  have key : ∀ n, ((2 ^ n : ℕ) : ℤ) • Rt n = Rt 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [← ih, ← hR.2 n, pow_succ, Nat.cast_mul, mul_smul, Nat.cast_ofNat, ofNat_zsmul]
  refine ⟨Rt (t + 1), (key (t + 1)).trans hR.1, fun g => ?_⟩
  rw [show cfun (n := 1) (BP.selFst (kx (hFull := hFull) hR)) (fun _ => g) = globalKummerFun hR g from rfl,
    coe_projLev, globalKummerFun_pt]
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.E3.NoChainBZ
