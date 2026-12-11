import Lean

/-! Check every declaration owned by a requested module, including private declarations. -/

open Lean

unsafe def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "supply at least one module to audit"
  let modules := args.map String.toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (modules.toArray.map fun m => { module := m }) {} (loadExts := true)
  let mods := env.header.moduleNames
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    unless modules.contains mods[idx.toNat]! do continue
    count := count + 1
    let deps ← (collectAxioms (m := CoreM) decl).toIO'
      { fileName := "audit_axioms", fileMap := default } { env }
    for dep in deps do
      unless allowed.contains dep do
        throw <| IO.userError s!"{mods[idx.toNat]!}: {decl} depends on forbidden axiom {dep}"
  if count == 0 then throw <| IO.userError "no declarations found"
  IO.println s!"Checked {count} declarations in {modules.length} modules."
