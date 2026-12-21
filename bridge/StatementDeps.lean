import ZInQBridge
open Lean

/-!
Run from `bridge/` with `lake env lean StatementDeps.lean`, after `lake build`. It writes `statement-deps.tsv`: for
each statement the bridge proves or assumes, one line for each constant that the statement depends on, with the
statement, the constant's module, its kind, the declaration that holds it and that declaration's first and last line.
A constant's dependencies are the constants in its type, and in its body unless it is a theorem.
`statement_report.py` reads the file.
-/

/-- The kernel statements that the bridge proves, the two forms of the statement it assumes (the input of
Lemma 5.4), and the two statements of this package from which it also proves the headline. -/
def bridgeStatements : List Name :=
  [``ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine,
   ``ZInQ.LogContactMin,
   ``ZInQ.SixContactMinExists,
   ``ZInQ.BhargavaBurungale.ClassicalABC,
   ``ZInQ.Headline,
   ``ZInQ.PoleCompleteness,
   ``ZInQ.Manuscript.PoleS12.CasselsTateSquareCurves,
   ``ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic,
   ``ZInQ.Bridge.VanishingAtOneCurves,
   ``ZInQ.Bridge.RootNumberNegOneCurves]

/-- What the meaning of a constant depends on. -/
def statementDeps (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++
  (match ci with
   | .defnInfo v => v.value.getUsedConstants
   | .opaqueInfo v => v.value.getUsedConstants
   | .inductInfo v => v.ctors.toArray
   | .ctorInfo v => #[v.induct]
   | .recInfo v => v.all.toArray
   | _ => #[])

partial def statementClosure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then statementClosure env rest seen else
    match env.find? n with
    | none => statementClosure env rest (seen.insert n)
    | some ci => statementClosure env ((statementDeps ci).toList ++ rest) (seen.insert n)

def constantKind : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | .quotInfo _ => "quot"

/-- The declaration that holds `n` and its first and last line: `n` itself, or the nearest enclosing name that has
declaration ranges (an auxiliary constant such as `X._proof_1` belongs to `X`). The holder must be declared in the
module `home` of `n`, since the lines are lines of that module's file: a constant that another module generates for
a declaration, such as `List._sizeOf_1` in `Init.SizeOf`, has no holder. -/
partial def holder (env : Environment) (home : ModuleIdx) (n : Name) : CoreM (Option (Name × Nat × Nat)) := do
  let ranges? (d : Name) : CoreM (Option (Name × Nat × Nat)) := do
    if env.getModuleIdxFor? d != some home then return none
    let some r ← findDeclarationRanges? d | return none
    return some (d, r.range.pos.line, r.range.endPos.line)
  if let some found ← ranges? n then return some found
  if n.isAnonymous || n.getPrefix.isAnonymous then return none
  let user := privateToUserName n
  if user != n then
    for candidate in [user, user.getPrefix] do
      if let some found ← ranges? candidate then return some found
  holder env home n.getPrefix

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let mut lines : Array String := #[]
  for statement in bridgeStatements do
    let closure := statementClosure env [statement] {}
    let mut own : Array String := #[]
    for n in closure.toList do
      let some idx := env.getModuleIdxFor? n | continue
      let module := env.header.moduleNames[idx.toNat]!
      let kind := match env.find? n with | some ci => constantKind ci | none => "?"
      match ← holder env idx n with
      | some (decl, first, last) => own := own.push s!"{statement}\t{module}\t{kind}\t{n}\t{decl}\t{first}\t{last}"
      | none => own := own.push s!"{statement}\t{module}\t{kind}\t{n}\t-\t0\t0"
    logInfo m!"{statement}: {own.size} constants"
    lines := lines ++ own.qsort
  IO.FS.writeFile "statement-deps.tsv" (String.intercalate "\n" lines.toList ++ "\n")
