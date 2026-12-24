import ChallengeDeps
import Submission.ArithmeticProgression.Count
import Submission.Finite.Mean
import Submission.GreenTao.CofinalPrimeTransference
import Submission.GreenTao.FinalTransferenceAssembly
import Submission.GreenTao.Parameters
import Submission.Hypergraph.SourceFullBundleRemovalAssembly
import Submission.Primes.ReducedResidues
import Submission.Primes.WTrick
import Submission.Sieve.CyclicMajorant
import Submission.Sieve.SmoothCutoff
import Submission.Sieve.StandardCyclicLinearForms
import Submission.Szemeredi.OrderedRemoval
import Submission.Transference.RelativeCountingParameterSelection
import Submission.Transference.RelativeSzemeredi

open LeanEval.NumberTheory

namespace Submission

theorem green_tao : ContainsArbitraryAPs {p : ℕ | Nat.Prime p} := by
  refine
    GreenTao.containsArbitraryAPs_primes_of_orderedRemoval_of_linearForms
      ?_ GreenTao.hasStandardCyclicMajorantLinearForms
  intro k hk
  have hrank : k - 1 = (k - 2) + 1 := by omega
  rw [hrank]
  exact
    GreenTao.hasUniformOrderedPatternRemoval_sourceFull
      k (k - 2) (by omega)

end Submission
