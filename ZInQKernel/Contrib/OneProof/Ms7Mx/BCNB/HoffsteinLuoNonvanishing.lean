import ZInQKernel.Contrib.CloudB3RC53.Hasse.Final
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaLevel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TwistDictionary_Uses
import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.TwistedFE

/-!
# Nonvanishing for the genus partner from Hoffstein–Luo

Theorem 5.3 uses the existence clause of Bump–Friedberg–Hoffstein for the genus
partner. A discriminant supplied by the theorem of Hoffstein–Luo has the same
prescribed splitting, and its nonzero central value determines its sign.
-/

namespace ZInQ.Manuscript.RC.Nonvanishing

/-- The existence conclusion of BFH (ii) follows from Hoffstein–Luo and the
functional equation for twists split at all bad primes. -/
theorem bfhNonvanishing_of_hoffsteinLuo (hHL : HoffsteinLuo) (hTS : BFHTwistSign) :
    BFHNonvanishing := by
  intro A hA hM w hw S hS hbad
  obtain ⟨D, hD, -, -, hsplit, hL⟩ := (hHL A hA hM S hS hbad).nonempty
  have htw := hTS A hA hM w hw D hD (fun p hp hpbad => hsplit p (hbad p hp hpbad))
  have hsign := congrArg Int.sign (rootNumber_eq_one_of_centralNonzero htw hL)
  refine ⟨D, hD, Int.sign_eq_one_iff_pos.mp ?_, hsplit, hL⟩
  rw [mul_comm w D, Int.sign_mul]
  simpa only [Int.sign_mul, Int.sign_sign, Int.sign_one] using hsign

/-- The genus-partner nonvanishing from the Hoffstein–Luo print already used
by Theorem 5.3, using its existing newforms and the proved twist equation. -/
theorem bfhNonvanishing_of_hoffsteinLuoPrintNB
    (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hHL : PrintsAnalytic.HoffsteinLuoTheorem) : BFHNonvanishing :=
  bfhNonvanishing_of_hoffsteinLuo
    (FromRC8.hoffsteinLuo_of_curveNB
      (TwistDictionary.hoffsteinLuoCurve_of_printNB hHL hM
        ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved))
    (FromRC8.bfhTwistSign_of_curveNB
      (TwistDictionary.twistedRootNumberCurve_of_printNB
        PrintsAnalytic.twistedFunctionalEquation_proved hM
        ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
      (GlueSweep.Ana.levelSupport_of_modularNewformNB hM))

end ZInQ.Manuscript.RC.Nonvanishing
