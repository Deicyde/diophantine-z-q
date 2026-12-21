import ZInQBridge.RootNumber.Sign

/-!
Walk the type and proof of exactly one theorem. Use the same declaration edges as the
merged bridge's ProofCheck.lean. Assign each name a stable ID on discovery and emit its direct
dependencies. The independent lean4export check additionally packages complete inductive blocks.
This file is an audit tool. Neither the solution nor the challenge imports it.
-/

open Lean

example : ZInQ.Headline := ZInQ.Bridge.headline
example : ∃ n : ℕ, ∃ P : MvPolynomial (Fin (n + 1)) ℤ, ∀ q : ℚ,
    (∃ w : Fin n → ℚ, MvPolynomial.eval₂ (Int.castRingHom ℚ) (Fin.cons q w) P = 0) ↔
      ∃ z : ℤ, (z : ℚ) = q := ZInQ.Bridge.headline

#print axioms ZInQ.Bridge.headline

private def kindAndBody (ci : ConstantInfo) : String × Array Name :=
  match ci with
  | .defnInfo v   => ("def", v.value.getUsedConstants)
  | .thmInfo v    => ("theorem", v.value.getUsedConstants)
  | .opaqueInfo v => ("opaque", v.value.getUsedConstants)
  | .inductInfo v => ("inductive", v.ctors.toArray)
  | .ctorInfo v   => ("constructor", #[v.induct])
  | .recInfo v    => ("recursor", v.all.toArray)
  | .axiomInfo _  => ("axiom", #[])
  | .quotInfo _   => ("quotient", #[])

private def cell (n : Name) : String :=
  (((n.toString.replace "\\" "\\\\").replace "\t" "\\t").replace "\n" "\\n").replace "\r" "\\r"

private def writeClosure (env : Environment) (root : Name) (dir : System.FilePath) : IO Nat := do
  IO.FS.createDirAll dir
  let out ← IO.FS.Handle.mk (dir / "declarations.tsv") .write
  let graph ← IO.FS.Handle.mk (dir / "dependencies.tsv") .write
  let mods ← IO.FS.Handle.mk (dir / "imports.txt") .write
  for mod in env.header.moduleNames do mods.putStrLn (cell mod)
  out.putStrLn "id\tdeclaration\tmodule\tkind"
  graph.putStrLn "id\tdirect_dependency_ids"
  let mut todo := #[root]
  let mut ids : Std.HashMap Name Nat := ({} : Std.HashMap Name Nat).insert root 0
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    let some ci := env.find? n | throw (IO.userError s!"Unknown declaration {n}")
    let some idx := env.getModuleIdxFor? n | throw (IO.userError s!"Missing source module for {n}")
    let mod := env.header.moduleNames[idx.toNat]!
    let (kind, body) := kindAndBody ci
    out.putStrLn s!"{i}\t{cell n}\t{cell mod}\t{kind}"
    let mut deps := #[]
    let mut marked : Std.HashSet Nat := {}
    for dep in ci.type.getUsedConstants ++ body do
      let id := ids.getD dep todo.size
      if id == todo.size then
        ids := ids.insert dep id
        todo := todo.push dep
      unless marked.contains id do
        marked := marked.insert id
        deps := deps.push (toString id)
    graph.putStrLn s!"{i}\t{String.intercalate " " deps.toList}"
    i := i + 1
  out.flush
  graph.flush
  mods.flush
  return i

open Lean Elab Command in
run_cmd liftCoreM do
  let root := ``ZInQ.Bridge.headline
  let env ← getEnv
  let some (.thmInfo decl) := env.find? root | throwError "Missing theorem"
  unless decl.type == mkConst ``ZInQ.Headline do throwError "Unexpected type {decl.type}"
  let axioms ← collectAxioms root
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  unless axioms.size == allowed.length && allowed.all (fun n => axioms.contains n) do
    throwError "Unexpected axioms {axioms}"
  let dir := (← IO.getEnv "CLOSURE_DIR").getD "source/closure"
  let size ← writeClosure env root dir
  logInfo m!"{root} : {decl.type} has {size} reachable constants"
  unless size == 496680 do throwError "Closure differs from the merged bridge audit"
