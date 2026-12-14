import Lean
import Lean.Replay

/-! Resubmit project declarations to the Lean kernel, starting from the
third-party imports of the first module. No project theorem is imported
into the initial environment. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`Crystal.Geometry, `Crystal.Counting, `Crystal.Shell,
    `Crystal.Formula, `Crystal.Network, `Crystal.HexSites, `Crystal]
  let (first, _) ← readModuleData (← findOLean `Crystal.Geometry)
  let mut env ← importModules first.imports {}
  if env.contains `Crystal.A403066 then
    throw (IO.userError "target already imported")
  for mod in modules do
    let (data, _) ← readModuleData (← findOLean mod)
    let mut defs : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      if !c.isPartial && !c.isUnsafe then
        if c.isAxiom then throw (IO.userError s!"local axiom: {c.name}")
        defs := defs.insert c.name c
    env ← Environment.replay defs env
    IO.println s!"Kernel replay: {mod} / {defs.size} declarations"
  for name in #[`Crystal.origin_hex, `Crystal.A403066, `Crystal.boundary, `millionth_shell] do
    unless env.contains name do
      throw (IO.userError s!"missing after replay: {name}")
  IO.println "Kernel replay complete."
