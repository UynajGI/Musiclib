import Lean

/-- Check the rendered references and their transitive axiom dependencies. -/
unsafe def main : IO Unit := do
  let decls ← IO.FS.lines "Blueprint/lean_decls"
  if decls.isEmpty then throw <| IO.userError "Blueprint: empty Lean declaration list"
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let env ← Lean.importModules #[{ module := `Musiclib }] {} (loadExts := true)
  for decl in decls do
    let name := decl.toName
    unless env.contains name do
      throw <| IO.userError s!"Blueprint: unknown Lean declaration '{decl}'"
    let axioms ← (Lean.collectAxioms (m := Lean.CoreM) name).toIO'
      { fileName := "Blueprint/lean_decls", fileMap := default } { env }
    if axioms.contains ``sorryAx then
      throw <| IO.userError s!"Blueprint: '{decl}' depends on sorryAx"
  IO.println s!"Blueprint: checked {decls.size} Lean declaration reference(s)."
