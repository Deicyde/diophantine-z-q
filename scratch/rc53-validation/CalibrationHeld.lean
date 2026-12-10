import ZInQKernel.Contrib.OneProof.Ms7Mx.CalB.HD.Witness
import Lean

/-!
The dependency walk for the calibration Selmer duality group, using the held gate,
watch list, and rule 24 from `scratch/milne-thm125/BaseWalk.lean`. The exports and
the existing inputs and lemmas are compared in the same import environment.
-/

open Lean Elab Command

namespace CalibrationHeld

def modOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!).toString
  | none => "_this_file"

def hasSub (s p : String) : Bool := (s.splitOn p).length > 1

def cstComponents (n : Name) : Bool :=
  let cs := n.components
  let pat : List Name := [`ZInQ, `Contrib, `CloudB3RC53, `CST]
  (List.range cs.length).any fun i => (cs.drop i).take 4 == pat

/-- The kit held gate (module patterns, CST component or substring, lower-case `_`-stripped name patterns). -/
def isHeld (env : Environment) (n : Name) : Bool :=
  let s := n.toString
  let sl := s.toLower.replace "_" ""
  let m := modOf env n
  let ml := m.toLower.replace "_" ""
  hasSub m "ZInQKernel.Contrib.CloudB3RC53.Prints" || hasSub m "PrintsArith" ||
  hasSub m "Transgression" || hasSub m "CloudW07JacobiansCurves" ||
  hasSub ml "katobridge" || hasSub ml "heckepin" || hasSub ml "residuetrace" ||
  cstComponents n || hasSub s "ZInQ.Contrib.CloudB3RC53.CST" || hasSub sl "residuetrace" ||
  hasSub sl "corestringlength" || hasSub sl "katobridge" || hasSub sl "heckepin"

/-- The watch list of walk rule 23, by defining module. -/
def watchHit (env : Environment) (n : Name) : Bool :=
  let s := n.toString
  let m := modOf env n
  (s == "PrintsArith.instDecidableEqQbar" && hasSub m "PrintsArith") ||
  (s == "PrintsArith.instDecidableEqPadic_zInQKernel" && hasSub m "PrintsArith") ||
  (s == "IsRegularLocalRing.isDomain" && hasSub m "CloudW07JacobiansCurves") ||
  (s == "AlgebraicGeometry.GrpObj.isSeparated_hom" && hasSub m "CloudW07JacobiansCurves")

/-- The constants one step from a non-held constant (walk rule 24). -/
def successors (ci : ConstantInfo) : Array Name := Id.run do
  let mut cs := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then
    cs := cs ++ v.getUsedConstants
  match ci with
  | .inductInfo iv => cs := cs ++ iv.ctors.toArray ++ iv.all.toArray ++ #[mkRecName iv.name]
  | .ctorInfo cv => cs := cs.push cv.induct
  | .recInfo rv => cs := cs ++ rv.all.toArray
  | _ => pure ()
  return cs

def walk (env : Environment) (roots : Array Name) : NameSet × NameSet × NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut held : NameSet := {}
  let mut flags : NameSet := {}
  let mut todo : Array Name := roots
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if watchHit env n then flags := flags.insert n
    -- the held gate comes before the lookup: a held constant is never entered
    if isHeld env n then
      held := held.insert n
      continue
    match env.find? n with
    | none => pure ()
    | some ci =>
      for c in successors ci do
        if !seen.contains c then todo := todo.push c
  return (seen, held, flags)

end CalibrationHeld

#check ZInQ.Contrib.OneProof.Ms7Mx.CalB.HD.selDualityPrint_of_bookProps

open CalibrationHeld in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let exports :=
    #[`ZInQ.Contrib.OneProof.Ms7Mx.CalB.HD.selDualityPrint_of_bookProps,
      `ZInQ.Contrib.OneProof.Ms7Mx.CalB.HD.card_selH_reflect,
      `ZInQ.Contrib.OneProof.Ms7Mx.CalB.HD.nv_elemData_book]
  let baseline :=
    #[`ZInQ.Contrib.OneProof.Ms2Calibration.Disk.SelDualityPrint,
      `ZInQ.Manuscript.RC.Wiring.CalibrationBookProps,
      `ZInQ.Manuscript.RC.CalibrationLeaf.hfinite_of_genuine,
      `ZInQ.Manuscript.RC.CalibrationLeaf.h2_of_genuine,
      `ZInQ.Manuscript.RC.CalPoint.bookDuality,
      `ZInQ.Contrib.RC53Assist.CalibrationShape.canonicalCentralReductionMap_quasiIso]
  for root in exports ++ baseline do
    unless (env.find? root).isSome do
      throwError m!"Missing root {root}"
  let (baseSeen, baseHeld, baseWatch) := walk env baseline
  let (seen, held, watch) := walk env exports
  let newHeld := held.toList.filter fun name => !baseHeld.contains name
  let newWatch := watch.toList.filter fun name => !baseWatch.contains name
  let newPrints := seen.toList.filter fun name =>
    if held.contains name || baseSeen.contains name then false
    else
      let spelling := name.toString
      spelling.endsWith "Print" || spelling.endsWith "Printed"
  logInfo m!"Calibration exports: {seen.size} reachable constants, {held.size} held stops"
  logInfo m!"Existing inputs and lemmas: {baseSeen.size} reachable constants, {baseHeld.size} held stops"
  for name in held.toList do
    let origin := if baseHeld.contains name then "existing" else "new"
    logInfo m!"{origin}: {name} ({modOf env name})"
  logInfo m!"New held stops: {newHeld.length} {newHeld}"
  logInfo m!"New watch-list hits: {newWatch.length} {newWatch}"
  logInfo m!"New constants ending in Print or Printed: {newPrints.length} {newPrints}"
