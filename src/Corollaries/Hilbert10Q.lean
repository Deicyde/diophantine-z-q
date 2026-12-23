import SolutionDefinitions.Hilbert10Q
import ZInQKernel.Target
import ZInQKernel.Contrib.H10Reduction

namespace ZInQ.Hilbert10

/-- **Hilbert's tenth problem over `ℚ`**, from its negative answer over `ℤ`, given a Diophantine
definition of `ℤ` in `ℚ`. The reduction is `ZInQ.Contrib.H10Reduction.rational_not_computable`,
whose predicates are those of the challenge. -/
theorem target_of_headline (h : ZInQ.Headline) : target :=
  ZInQ.Contrib.H10Reduction.rational_not_computable h

end ZInQ.Hilbert10
