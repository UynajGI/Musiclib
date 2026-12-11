import Lean

/-- Look up the names collected by leanblueprint in the compiled public library. -/
unsafe def main : IO Unit := do
  let decls ← IO.FS.lines "Blueprint/lean_decls"
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.withImportModules #[{ module := `Musiclib }] {} fun env => do
    for decl in decls do
      unless env.contains decl.toName do
        throw <| IO.userError s!"Blueprint: unknown Lean declaration '{decl}'"
    IO.println s!"Blueprint: checked {decls.size} Lean declaration reference(s)."
