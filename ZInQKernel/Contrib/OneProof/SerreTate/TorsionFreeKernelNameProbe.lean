import ZInQKernel.Contrib.AllContrib

/-!
# Name probe on main (draft check only, not for landing)
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let n1 := `ZInQ.SerreTate.modulus
  let n2 := `ZInQ.SerreTate.eq_one_of_isOfFinOrder
  let n3 := `ZInQ.SerreTate.reduceAut
  logInfo m!"name probe: {n1} present = {env.contains n1}"
  logInfo m!"name probe: {n2} present = {env.contains n2}"
  logInfo m!"name probe: {n3} present = {env.contains n3}"

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let hits := env.constants.fold
    (fun (acc : Array Name) (n : Name) (_ : ConstantInfo) =>
      if (`ZInQ.SerreTate).isPrefixOf n then acc.push n else acc) #[]
  logInfo m!"name probe: constants under ZInQ.SerreTate in the whole tree = {hits.size}"
