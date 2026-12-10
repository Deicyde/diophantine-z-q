import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd
import ZInQKernel.Contrib.OneProof.RC.ClassicalEulerFactors.Parity

/-!
# The root number in Theorem 5.3 from analytic parity

Dokchitser–Dokchitser, Annals of Mathematics 172 (2010), Theorem 4.19,
gives parity of the analytic order directly. The weight-two newform at an
admissible curve supplies that order and the sign of its functional equation.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.BCNB

open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsAnalytic

/-- At an admissible curve with Selmer corank one, the sign of the functional
equation is `-1` by analytic parity and the newform of the odd twist. -/
theorem rootNumberNode_of_annals419_of_oddNewform (hP : DokchitserAnnalsThm419AtTwo)
    (hM : ModularNewformOdd) : RootNumberNode := by
  intro ℓ hadm hSel
  have hℓ : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hadm.1.ne'
  have hE : (Ecurve ℓ).IsElliptic := ZInQ.Manuscript.PoleRC.curve_isElliptic hℓ
  obtain ⟨N, hN, f, hf⟩ := hM.newformAt hE (hM.2.adm hadm)
  letI : NeZero N := hN
  simpa using rootNumber_of_annals419_of_isNewformOf hP hE hf hSel

end ZInQ.Contrib.OneProof.Ms7Mx.BCNB
