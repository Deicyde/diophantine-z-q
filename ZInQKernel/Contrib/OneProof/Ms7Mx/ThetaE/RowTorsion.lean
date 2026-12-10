import ZInQKernel.Contrib.OneProof.Ms7Mx.ThetaE.Theta
import ZInQKernel.Contrib.OneProof.RC.PMWire.TranslationBound

/-! The multiplier in the constructed theta setup satisfies the cusp
translation field of each odd row (tex 8295–8297). -/

noncomputable section

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped WeierstrassCurve

set_option autoImplicit false

namespace ZInQ.Manuscript.RC.ThetaE

open PMWire Wiring

theorem killsTranslation_thetaMult
    {R : Type} [CommRing R] [Algebra R ℚ] {ell N : ℕ} [Fact ell.Prime] [NeZero N]
    {K : Type} [Field K] [Algebra (ZMod ell) K] [DecidableEq K]
    {Ebar : WeierstrassCurve (ZMod ell)} {X : PMAdelic.CoarseFibre}
    {ℓ : ℕ} [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    {π : rationalSource N ⟶ ellipticTarget ((EcurveZ ℓ)⁄ℚ)}
    (G : GoodRow R ell N K Ebar X π) (L₀ : ℕ → ℤ → ℕ) (h : ℤ) (hℓ : 0 < ℓ) :
    G.KillsTranslation (thetaMult L₀ h hℓ) := by
  obtain ⟨hp, hq, hpq, hpΔ, hqΔ⟩ := goodPair_spec hℓ
  letI : Fact (goodPair hℓ).1.Prime := ⟨hp⟩
  letI : Fact (goodPair hℓ).2.Prime := ⟨hq⟩
  exact G.killsTranslation_twoPrime (EcurveZ ℓ) rfl hpq hpΔ hqΔ (L₀ ℓ h)

end ZInQ.Manuscript.RC.ThetaE
