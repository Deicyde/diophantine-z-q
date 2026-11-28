# rcleaves-scan-1128 results log

Base: main 4cf2d1088910d977abc50cd341cc07b794ec1336. Branch wip/rcleaves-scan-1128.

## Inputs

| file | md5 expected | md5 found |
|---|---|---|
| appendix-plan-1128.md | ae6bd8ead44869af9ae65fd91a5c9bc2 | ae6bd8ead44869af9ae65fd91a5c9bc2 (match) |
| keys.md | 21fabf6aa11646eba97a75d72da1af47 | 21fabf6aa11646eba97a75d72da1af47 (match) |
| rc-steps.tsv | 2716cb44c70a51300256852aaa4a6132 | 2716cb44c70a51300256852aaa4a6132 (match) |

rc-steps.tsv rows per field: calibration 156, eq35 26, address 24, base_zero 16, prim_regular 10,
aux_factor 6, clearing_model 6, even_upper 5, stage_support 5, common_coordinate 2, companion 2.

## Build state (blocks most type-checks)

- The worktree's `.lake/build` holds oleans for 10625 of 13892 ZInQKernel modules. The import closure of
  `RC.Wiring.Leaves` has 2505 local modules, 637 without an olean. No `RC/` module has an olean at
  all (`.lake/build/lib/lean/ZInQKernel/Contrib/OneProof/RC` does not exist).
- The brief forbids `lake build` and running Lean on repository files, so a scratch file that imports an
  `RC/` module fails with a missing-olean error. Per target (closure size; missing oleans):
  EvenReading.DensityLeaf 1870/145, AddressGenuine.DensityLeaf 1818/101, AuxInputs.Assembly 1961/179,
  EvenUpperCubes.Application 1985/201, AppE32Fixed.Fixed 1632/108, GlueSweep.EvenKato 1666/76,
  KsplitHpacket.Packet 1983/199, Wiring.StageData 1945/165, Wiring.CompanionLeaf 1330/17,
  Wiring.GenuineEq35R 1419/106, Wiring.CalibrationLeaf3 1381/62, Wiring.CommonCoordinate9 2111/350,
  Wiring.GenuineSwitchHPK 1412/99, Wiring.ClearingFull 1434/120, Wiring.BaseZeroText 1415/98,
  Wiring.AuxFactor3 1598/80, Wiring.EvenUpper3 1602/84.
- Consequence: a check is run only where a scratch file can import modules that do have oleans and
  restate the rest; everything else is marked UNCHECKED (reason: olean closure not built).
