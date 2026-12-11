import ZInQKernel.OneProof.H.TailZ123
import ZInQKernel.OneProof.TYZSplit
import ZInQKernel.OneProof.TopChain
import ZInQKernel.Contrib.TYZChain.Main
import ZInQKernel.Contrib.OneProof.RingClassLattice
import ZInQKernel.Contrib.OneProof.TYZLemma29Mod2
import ZInQKernel.Contrib.OneProof.FHNonvanishing
import ZInQKernel.Contrib.OneProof.BFHGamma0
import ZInQKernel.Contrib.OneProof.LegendreThreeSquares
import ZInQKernel.Contrib.OneProof.TYZThm21At31
import ZInQKernel.Contrib.OneProof.JonesPall
import ZInQKernel.Contrib.OneProof.ThetaWeierstrass8
import ZInQKernel.Contrib.OneProof.HeegnerPointRationalCd
import ZInQKernel.Contrib.OneProof.GrossConjugationCd
import ZInQKernel.Contrib.OneProof.GrossZagierAlgebraic
import ZInQKernel.Contrib.OneProof.GrossZagierScheme
import ZInQKernel.Contrib.OneProof.EtaW32Character
import ZInQKernel.Contrib.OneProof.TYZTestVectorExists
import ZInQKernel.Contrib.OneProof.Gamma0QExpansion
import ZInQKernel.Contrib.OneProof.TYZProp23Printed
import ZInQKernel.Contrib.OneProof.ShimuraMainCM
import ZInQKernel.Contrib.OneProof.HCMLattice
import ZInQKernel.Contrib.OneProof.TYZLcalOne
import ZInQKernel.Contrib.OneProof.TYZThm33Alg
import ZInQKernel.Contrib.OneProof.TYZThm33Curve
import ZInQKernel.Contrib.OneProof.GrossZagierSplitUnique
import ZInQKernel.Contrib.OneProof.TYZThm21Span

/-!
# The whole proof on Route K in one theorem

`ZInQ.OneProof.frozenTargetRouteK` derives the frozen target `ZInQ.FrozenTarget` on Route K: pole
completeness for the congruent number curves `y² = x(x - ℓ)(x + ℓ)` (`ZInQ.PoleCurve.congruent`)
instead of the manuscript's curves. `ZInQ.OneProof.frozenTarget` (`OneProof/Main.lean`) is the
manuscript's route; the two theorems share the height side and prove the same statement.

* H: `HDec.HSyn.sixContactMin_of_open116` proves `ZInQ.SixContactMin` from the open height leaves,
  as in `OneProof/Main.lean`.
* TYZ: `ThetaWP8.tyzThm35ReadingA_noHX` proves reading A of Tian–Yuan–Zhang Theorem 3.5(2) from
  TYZ Theorem 2.1 read as a span (`h21S`), Shimura 1971 Theorem 5.4 (`hCM`) and TYZ Theorem 3.3 for
  some curve model (`h33c`); the other inputs of the chain are proved.
* GZ and assembly:
  `ZInQ.GZStatements.frozenTarget_of_sixContactMin_tyzThm35ReadingA_fhNonvanishingCd_grossZagierHeegnerCd`
  proves the target from H, reading A, the nonvanishing clause of Bump–Friedberg–Hoffstein (`hBFH`)
  and Gross–Zagier for the curves `C_d` (`hGZss`), through the certified-rank hypothesis CR₃ and
  `ZInQKernel/MainRouteK.lean`.

The file is the one-proof theorem of the tag `route-k-final`, with the height side of main.
-/

namespace ZInQ.Contrib.TYZChain

open ZInQ.Contrib.TYZDecomp ZInQ.Contrib.TYZGenus

/-- **Theorem 1.1 on Route K, from every statement still open.** The height leaves `r`, `t`, `l` are
those of `ZInQ.OneProof.frozenTarget`; the five other hypotheses are statements from
Tian–Yuan–Zhang, Shimura, Bump–Friedberg–Hoffstein and Gross–Zagier, in the forms the tag's chain
reads them (`route-k-final`). -/
theorem _root_.ZInQ.OneProof.frozenTargetRouteK
    (r : HDec.HSyn.OpenResearchLeaves94) (t : HDec.HSyn.OpenTextbookLeaves18) (l : HDec.HSyn.OpenAddedLeaves31)
    (h21S : ZInQ.Contrib.H21CSteps.TYZThm21Span)
    (hCM : ZInQ.Contrib.HCMLattice.ShimuraThm54Local)
    (h33c : ZInQ.H33D1.TYZThm33CurveSome)
    (hBFH : ZInQ.BFHPrinted.BFHClauseIIGamma0)
    (hGZss : ZInQ.GZSplitUnique.GrossZagierCurveCdSplitSome) :
    ZInQ.FrozenTarget :=
  ZInQ.GZStatements.frozenTarget_of_sixContactMin_tyzThm35ReadingA_fhNonvanishingCd_grossZagierHeegnerCd
    (HDec.HSyn.sixContactMin_of_open116 r t l)
    (ThetaWP8.tyzThm35ReadingA_noHX (ZInQ.Contrib.LcalOne.tyzThm11Integral_of_thm21C_only (ZInQ.Contrib.H21CSteps.tyzThm21PairsC_of_span h21S)) (H29Split.tyzLemma29Mod2_of_sixLeaves ZInQ.Contrib.OneProof.LegendreThreeSquares.legendreThreeSquares_proof
      ZInQ.Contrib.OneProof.JonesPall.jonesPall_proof ZInQ.Contrib.HfxProof.tyzTestVectorExists (ZInQ.Contrib.TYZGenusFold.tyzLemma29PrintedNe3_of_thm21C (ZInQ.Contrib.H21CSteps.tyzThm21PairsC_of_span h21S)) ZInQ.Contrib.T21Proof.tyzThm21At31
      ZInQ.Contrib.HP23Proof.tyzProp23Printed) (ZInQ.Contrib.HCMLattice.shimuraMainCM_of_local hCM) (ZInQ.H33D1.tyzThm33_of_curveSome (ZInQ.Contrib.HCMLattice.shimuraMainCM_of_local hCM) h33c))
    (ZInQ.GZStatements.fhNonvanishingCd_of_fhNonvanishing (ZInQ.BFHPrinted.fhNonvanishing_of_bfhClauseIIGamma0 hBFH))
    (ZInQ.Heegner32.grossZagierHeegnerCd_of_printed (ZInQ.Contrib.HCMLattice.shimuraMainCM_of_local hCM) (ZInQ.GZAlg.grossZagierFormulaCd_of_alg (ZInQ.GZSplitUnique.grossZagierAlgOptCd_of_splitSome hGZss) ZInQ.Contrib.Gamma0QExp.gamma0QExpansion_proof
      ZInQ.Contrib.OneProof.EtaW32Character.etaW32Character_proof)
      ZInQ.GZConj.grossConjugationCd)

end ZInQ.Contrib.TYZChain

#print axioms ZInQ.OneProof.frozenTargetRouteK
