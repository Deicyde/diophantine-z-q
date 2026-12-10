import ZInQKernel.Contrib.OneProof.Ms78Final.FitN6EREFR
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ParityAnnals

/-!
# The genus inputs of Theorem 5.3 from published analytic parity

Build the genus leaves used by the S8PA statement. The level-24 modularity
input and the existing Euler-factor results give the newforms needed to use
Dokchitser–Dokchitser, Annals of Mathematics 172 (2010), Theorem 4.19.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms77Final

open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.GenusData
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent
open AlgebraicGeometry CategoryTheory MonObj PkgI3
open scoped Classical

/-- The genus inputs at the admissible curves, with the functional-equation sign
proved from analytic parity. The modularity inputs are the ones used by
`GenusLeavesNB.modularNewform`. -/
def GenusLeaves77NBFR.ofAnnals419
    (kolyvagin : KolyvaginThm1Printed) (cst : CST.CSTThm11Split)
    (es24 : ZInQ.Manuscript.PoleS12.HRankV1.ES24)
    (parity : PrintsAnalytic.DokchitserAnnalsThm419AtTwo)
    (carayolEulerFactors : Carayol1986RationalNewformEulerFactors)
    (rigidityRow : IsogenyLocalPolynomialQ)
    (shimuraRational : Ms7Mx.G3a.ShimuraThm1AtCurve)
    (faltingsKor2 : Ms7Mx.R3.Faltings1983Kor2SchemeQAll)
    (tate1974Thm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2)
    (elkik : ∀ (N : ℕ) [NeZero N], ElkikPrint.ManinDrinfeldTorsion N (J0Cusps.algebraicCuspClass N))
    (cmDict : Ms7Mx.R6b.CMLatticeDictionary) : GenusLeaves77NBFR where
  P :=
    { kolyvagin := kolyvagin
      dd := Ms7Mx.BCNB.rootNumberNode_of_annals419_of_oddNewform parity
        (Ms7Mx.G3a.modularNewform_of_matchingNB
          (Ms7Mx.BCNB.oddModular_of_es24 es24)
          (shimuraMatchingRational_of_thm352
            ZInQ.Contrib.CuspFormIntegralBasis.shimura71Thm352_proved)
          carayolEulerFactors
          (faltingsRigidity_of_kor2_row faltingsKor2 tate1974Thm2 rigidityRow))
      cst := cst
      es24 := es24 }
  carayolEulerFactors := carayolEulerFactors
  rigidityRow := rigidityRow
  shimuraRational := shimuraRational
  faltingsKor2 := faltingsKor2
  tate1974Thm2 := tate1974Thm2
  elkik := elkik
  cmDict := cmDict

end ZInQ.Contrib.OneProof.Ms77Final
