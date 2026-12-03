# The remaining hypotheses

The Lean proof of [Theorem 5.3](restricted-converse.md) is one theorem whose hypotheses are the steps not yet
proved in Lean. This page lists them for the theorem the project's records count
(`docs/research/hrc-one-level-ratings.md`), with the rating the records give each printed input (they count 44
printed inputs: 24 LEAF and 20 GLUE). None of them is proved here, and `ZInQ.OneProof.frozenTarget` still
takes Theorem 5.3 itself as the hypothesis `hRC`.

Main also has a later edition, `restrictedConverseGenuine_of_leavesMS78N5Q`, which the records do not count
yet.

## Depends on

- [Theorem 5.3: the restricted converse](restricted-converse.md)

## Lean

The theorem is `ZInQ.Contrib.OneProof.Ms78Final.restrictedConverseGenuine_of_leavesMS78N4Q`
(`ZInQKernel/Contrib/OneProof/Ms78Final/FitN4.lean`). A rating of "-" marks a hypothesis the records list
elsewhere (a manuscript step, an interface or data) or do not rate.

| # | Hypothesis | Type | Rating |
| --- | --- | --- | --- |
| 1 | `Lv` | `GenusLeaves77G4` | - |
| 2 | `hWN` | `Ms7Mx.WaldNV.WaldspurgerNonvanishingAt` | GLUE |
| 3 | `hW` | `PrintsAnalytic.WaldspurgerCor2` | GLUE |
| 4 | `hR` | `AppE.RamseyAlgebraicModel` | GLUE |
| 5 | `hA` | `∃ 𝒜 : ZInQ.Manuscript.RC.Ms7E21.AutomorphicGL2, 𝒜.PiOfNewform ∧ 𝒜.WaldspurgerThm5` | GLUE |
| 6 | `C₀` | `∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)` | - |
| 7 | `D₀` | `∀ ℓ : ℕ, ℤ → WData ℓ` | - |
| 8 | `serre` | `ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At` | - |
| 9 | `q21` | `Ms7E24.MilneADT_I_2_1_p26` | LEAF |
| 10 | `q23` | `Ms7E24.MilneADT_I_2_3_p26` | LEAF |
| 11 | `q28` | `Ms7E24.MilneADT_I_2_8_p26` | LEAF |
| 12 | `jw` | `Ms7E23.JannsenWingbergThm2` | LEAF |
| 13 | `nsw` | `Ms7E23.TameStructureNSW752` | LEAF |
| 14 | `rloc` | `MilneLocalFiniteness` | LEAF |
| 15 | `rglob` | `MilneGlobalFiniteness` | LEAF |
| 16 | `p51` | `Ms7E20.MilneADT_I_5_1_tc` | LEAF |
| 17 | `B` | `Ms7Mx.G3a.CalibrationBookPropsU4L` | - |
| 18 | `hPT` | `Ms7Mx.E6.PoitouTateH2Tail` | LEAF |
| 19 | `hD` | `ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae` | - |
| 20 | `hDT` | `∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm ∀ (K : Type) [Field K] [NumberField K], Ms...` | - |
| 21 | `Kq` | `CoreInputsMS77GQG4 D₀ (kSelectionG C₀ Ms7Mx.MQ.torsionExclusion) serre Lv.toGenusLeaves.cmJ (Ms7E...` | - |
| 22 | `Θ` | `∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h → ThetaSetup ((dataMG (...` | - |
| 23 | `hP` | `PrimRegularFinalG4 Lv.toGenusLeaves (coreMS77G4 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G) Θ` | - |
| 24 | `hε` | `UnitFinalG4 Lv.toGenusLeaves (coreMS77G4 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77G) Θ` | - |
| 25 | `pins` | `SetupPins74G4 Lv.toGenusLeaves (EmptyChain.coordBase6G4 (coreMS77G4 (Ms7E23.iwasawa_of_JW jw nsw)...` | - |
| 26 | `L` | `RCLeavesMS78N4 Lv.toGenusLeaves hWN hW hR (EmptyChain.coordBase6G4 (coreMS77G4 (Ms7E23.iwasawa_of...` | - |

### `Lv` : `GenusLeaves77G4`, 10 fields

| Field | Type | Kind | Rating |
| --- | --- | --- | --- |
| `P` | `ZInQ.Contrib.CloudB3RC53.Prints` | - | - |
| `shimuraEmbeddings` | `ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational` | - | GLUE |
| `carayolEulerFactors` | `ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEuler...` | - | GLUE |
| `faltingsRigidity` | `ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ` | - | GLUE |
| `shimuraRational` | `ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraThm1AtCurve` | - | GLUE |
| `faltingsKor2` | `Ms7Mx.R3.Faltings1983Kor2SchemeQAll` | PRINT | GLUE |
| `tate1974Thm2` | `ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2` | PRINT | LEAF |
| `elkik` | `∀ (N : ℕ) [NeZero N], ElkikPrint.ManinDrinfeldTorsion N (J0Cusps.algebraicCus...` | - | LEAF |
| `cmField` | `∀ (N : ℕ) [NeZero N], CMScope.CMFieldOfDefinitionScoped (X0Branch.model N)` | - | GLUE |
| `cmDict` | `Ms7Mx.R6b.CMLatticeDictionary` | - | LEAF |

### `hWN` : `Ms7Mx.WaldNV.WaldspurgerNonvanishingAt`, 3 fields

| Field | Type | Kind | Rating |
| --- | --- | --- | --- |
| `selection` | `∀ ℓ : ℕ, 0 < ℓ → ∀ (Sold T : Finset ℕ) (hstar : ℤ) (D₀ : ℕ), CompanionUnit.Ne...` | - | - |
| `address` | `∀ ℓ : ℕ, 0 < ℓ → ∀ k : ℤ, k < 0 → ∀ S : Finset ℕ, WNAt (qtwist (Ecurve ℓ) (k ...` | - | - |
| `source` | `∀ ℓ : ℕ, 0 < ℓ → ∀ (S : Finset ℕ) (D₀ : ℕ), WNAt (Ecurve ℓ) (-1) S D₀` | - | - |

### `B` : `Ms7Mx.G3a.CalibrationBookPropsU4L`, 4 fields

| Field | Type | Kind | Rating |
| --- | --- | --- | --- |
| `milneLocalDuality` | `Ms7Mx.MLDLevel.MilneLocalDualityPrintLevelwiseSign` | - | LEAF |
| `milneFiniteLocalDuality` | `MilneFiniteLocalDualityPrint` | - | LEAF |
| `milneGlobalDimensionTwo` | `ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo` | - | LEAF |
| `nekovarGlobalDuality` | `ZInQ.Contrib.RC53Assist.IntegralDuality.NekovarIntegralGlobalDuality` | - | - |

### `Kq` : `CoreInputsMS77GQG4`, 3 fields

| Field | Type | Kind | Rating |
| --- | --- | --- | --- |
| `ccl` | `CCLG D₀ kSel` | PRINT | GLUE |
| `EM` | `Ms7Mx.EmptyModelsE10G4 milne (h410OfGD hGD) h51 h23 hlcd hloc hglob (producer...` | MANUSCRIPT | - |
| `pins` | `∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h)....` | MANUSCRIPT | - |

### `pins` : `SetupPins74G4`, 2 fields

| Field | Type | Kind | Rating |
| --- | --- | --- | --- |
| `hI` | `∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : Is...` | - | - |
| `hB` | `∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : Is...` | - | - |

### `L` : `RCLeavesMS78N4`, 12 fields

| Field | Type | Kind | Rating |
| --- | --- | --- | --- |
| `hlPrint` (from `RCLeavesMS78N4Core`) | `PrintsAnalytic.HoffsteinLuoTheorem` | PRINT | GLUE |
| `hWeil` (from `RCLeavesMS78N4Core`) | `Ms7MW.WeilBaseFinie` | PRINT | LEAF |
| `mglR` (from `RCLeavesMS78N4Core`) | `ModularGaloisLeavesER78` | PRINT | - |
| `miyake` (from `RCLeavesMS78N4Core`) | `MiyakeThm4617` | PRINT | LEAF |
| `h3` (from `RCLeavesMS78N4Core`) | `∀ (ℓ : ℕ) (hadm : Adm ℓ), Even.EvenScalar32 (Ecurve ℓ) (3 * ℓ) (C₀ ℓ hadm.1)` | - | - |
| `p38` (from `RCLeavesMS78N4Core`) | `Ms7E24.MilneADT_I_3_8_GoodReduction_Kv` | PRINT | LEAF |
| `milne65` (from `RCLeavesMS78N4Core`) | `∀ (k : ℤ) S t, MilneADT_I_6_5_FixedLevelReading k S (curve t)` | READING | LEAF |
| `hIn` (from `RCLeavesMS78N4Core`) | `TateInertiaTrivialPrint` | PRINT | LEAF |
| `rows` (from `RCLeavesMS78N4Core`) | `∀ ℓ : ℕ, ∀ hadm : Adm ℓ, ∀ hSel : SelmerCorankOne (Ecurve ℓ), ∀ h : ℤ, ∀ hG :...` | - | GLUE |
| `eq35` (from `RCLeavesMS78N4Core`) | `∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (hG : Is...` | - | - |
| `eq35I` (from `RCLeavesMS78N4Core`) | `∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (hG : Is...` | - | - |
| `post` | `∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (hG : Is...` | - | - |

### `Lv.P` : `ZInQ.Contrib.CloudB3RC53.Prints`, 4 fields

| Field | Type | Kind | Rating |
| --- | --- | --- | --- |
| `bcdt` | `BCDTThmA` | - | GLUE |
| `kolyvagin` | `KolyvaginThm1Printed` | - | GLUE |
| `dd` | `DokchitserThm18` | - | GLUE |
| `cst` | `CST.CSTThm11Split` | - | GLUE |

### `L.mglR` : `ModularGaloisLeavesER78`, 1 fields

| Field | Type | Kind | Rating |
| --- | --- | --- | --- |
| `eisensteinBasis` | `EisensteinBasisWt2` | - | GLUE |

### `L.rows` : `OddRowLeaves74`, 2 fields

| Field | Type | Kind | Rating |
| --- | --- | --- | --- |
| `R` | `@ThetaRowLeaves74 P hM ℓ hadm W Θ.I Θ.L Θ.s (neZero_newformLevel P hadm.1) (n...` | - | - |
| `hL` | `MultiplierKillsNativeTorsion (Ecurve ℓ) Θ.I.f Θ.I.Lat Θ.I.κ W.hstar Θ.L` | - | - |

Rated inputs not found above as a hypothesis or a field (inside ∀-formula or `def` hypotheses, or named
otherwise in the records): `MilneIsogenyInvariance` (LEAF), `NSWLocalInvariantMod2` (LEAF),
`NSWPoitouTateMod2` (LEAF), `ddtThm31ae` (GLUE), `rep.gross` (GLUE), `rep.hleaf` (LEAF).

Generated by `scripts/roadmap/rc_reduction.py` at commit `9b5a86056398`.

## Sources

- [Section 7](../../sources/manuscript.md#section-7)
- [Section 8](../../sources/manuscript.md#section-8)
- [Section 9](../../sources/manuscript.md#section-9)
- [Appendix E](../../sources/manuscript.md#appendix-e)
- [Appendix F](../../sources/manuscript.md#appendix-f)
- [Appendix G](../../sources/manuscript.md#appendix-g)
