import ZInQKernel.Contrib.AllContrib

/-!
# Name probe on main (draft check only, not for landing)
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let n1 := `ZInQ.Manuscript.PoleS12.SilvermanRank.poleCompleteness_of_pointHyp_casselsIV
  let n2 := `ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV
  let n3 := `ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic
  logInfo m!"name probe: {n1} present = {env.contains n1}"
  logInfo m!"name probe: {n2} present = {env.contains n2}"
  logInfo m!"name probe: {n3} present = {env.contains n3}"
