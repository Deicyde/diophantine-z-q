# rc-genuine-even-address: results log

## Setup (base 98aa9549bb6853697441d782e1b501e1be077141)
- HEAD on the lane's work branch: yes; pin is an ancestor: yes (base = pin).
- git diff of cited files: no output.
- Leaves.lean lines: 208 211 215 235 386 392 409 427 466 501 534 574 577 580 585 594 602 606 608 615 749 (as at the pin).
- EvenReading/DensityLeaf.lean: 30 58 68; bridge statement lines 68-69 as quoted in the brief.
- ClassicalEulerFactors/Receiver.lean: 12 24 34.
- Definitions: 19 lines, all as at the pin.
- tex: 1760 2595 10258 10259 10508; line 10506 is `\end{proof}`.
- Main.lean hRC count 1; DECISIONS.md rule count 1.
- New names and directory at the merge-base: no output.
- Module list: `2506 1871 23 False`, the 23 names of the brief.
- Differences from the pin: none.

## Module
- ZInQKernel/Contrib/OneProof/RC/GenuineEvenAddress/Receiver.lean: statements exactly as the brief's item 1.
- Scan (advisory, by word search): no flagged word; the module docstring's markdown heading `#` was dropped to keep the file free of `#`.

## Builds
- (1) lake build ZInQKernel.Contrib.OneProof.RC.Wiring.Leaves: rc=0, 'Build completed successfully (11553 jobs).' (first attempt stopped by the session's 10-minute background limit, restarted; lake kept the finished modules).
- (2) the 23 modules, each with its own lake build, all rc=0:
  - ZInQKernel.Contrib.OneProof.RC.AppE.Assembly rc=0 :: Build completed successfully (10656 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.AppE.Galois rc=0 :: Build completed successfully (9467 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.AppE.Linear rc=0 :: Build completed successfully (9465 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.AppE.Phase rc=0 :: Build completed successfully (9464 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.AppE.Ramsey rc=0 :: Build completed successfully (9466 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.AppE.Rational rc=0 :: Build completed successfully (9468 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.Even.EvenPhase rc=0 :: Build completed successfully (9463 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.EvenReading.DensityLeaf rc=0 :: Build completed successfully (10918 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.EvenReading.Leaf rc=0 :: Build completed successfully (10917 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.EvenReading.Normalization rc=0 :: Build completed successfully (9485 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.EvenReading.Source rc=0 :: Build completed successfully (10686 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.GlueSweep.AnaForward rc=0 :: Build completed successfully (10635 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.GlueSweep.AnaNonvanishing rc=0 :: Build completed successfully (9758 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.GlueSweep.EvenLowerBound rc=0 :: Build completed successfully (10648 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.HalfIntegral.Cusps rc=0 :: Build completed successfully (2580 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.HalfIntegral.Fourier rc=0 :: Build completed successfully (3504 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.HalfIntegral.Multiplier rc=0 :: Build completed successfully (3724 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.HalfIntegral.ThetaGauss rc=0 :: Build completed successfully (3365 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.HalfIntegral.ThetaNonvanishing rc=0 :: Build completed successfully (3237 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.HalfIntegral.ThetaPoisson rc=0 :: Build completed successfully (3624 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.HalfIntegral.Translation rc=0 :: Build completed successfully (3506 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.HalfIntegral.Twist rc=0 :: Build completed successfully (9475 jobs). 
  - ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.Waldspurger rc=0 :: Build completed successfully (9429 jobs). 
- (3) lake build ZInQKernel.Contrib.OneProof.RC.GenuineEvenAddress.Receiver: rc=0, '✔ [11577/11577] Built ZInQKernel.Contrib.OneProof.RC.GenuineEvenAddress.Receiver (5.4s)', 'Build completed successfully (11577 jobs).' No warning in the new module; all five declarations elaborate as stated.

## Axioms (scratch/rc-genuine-even-address/Discharges.lean, lake env lean)
```
'ZInQ.Manuscript.RC.Wiring.PostLeavesGenuineEven.toPostLeaves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ZInQ.Manuscript.RC.Wiring.RCLeavesGenuineEven.toRCLeaves' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZInQ.Manuscript.RC.Wiring.restrictedConverseGenuine_of_genuineEvenLeaves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
No sorryAx.
