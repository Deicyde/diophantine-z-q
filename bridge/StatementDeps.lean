import ZInQBridge
open Lean

/-!
Run from `bridge/` with `lake env lean StatementDeps.lean`, after `lake build`. It writes `statement-deps.tsv`: one
line for each constant that the statement of Theorem 5.3, `ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine`,
depends on, with its module, its kind, the declaration that holds it and that declaration's first and last line.
A constant's dependencies are the constants in its type, and in its body unless it is a theorem.
`statement_report.py` reads the file.
-/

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
declaration ranges (an auxiliary constant such as `X._proof_1` belongs to `X`). -/
partial def holder (n : Name) : CoreM (Option (Name × Nat × Nat)) := do
  if let some r ← findDeclarationRanges? n then
    return some (n, r.range.pos.line, r.range.endPos.line)
  if n.isAnonymous || n.getPrefix.isAnonymous then return none
  let user := privateToUserName n
  if user != n then
    for candidate in [user, user.getPrefix] do
      if let some r ← findDeclarationRanges? candidate then
        return some (candidate, r.range.pos.line, r.range.endPos.line)
  holder n.getPrefix

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let closure := statementClosure env [``ZInQ.Manuscript.SelmerTwoPower.RestrictedConverseGenuine] {}
  let mut lines : Array String := #[]
  for n in closure.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let module := env.header.moduleNames[idx.toNat]!
    let kind := match env.find? n with | some ci => constantKind ci | none => "?"
    match ← holder n with
    | some (decl, first, last) => lines := lines.push s!"{module}\t{kind}\t{n}\t{decl}\t{first}\t{last}"
    | none => lines := lines.push s!"{module}\t{kind}\t{n}\t-\t0\t0"
  IO.FS.writeFile "statement-deps.tsv" (String.intercalate "\n" lines.qsort.toList ++ "\n")
  logInfo m!"statement-deps.tsv: {lines.size} constants"
