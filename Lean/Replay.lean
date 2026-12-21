import Lean.Replay
import Lean.CoreM
open Lean

def main (_args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names ← IO.FS.lines "modules.txt"
  let mods := names.toList.map String.toName
  if mods.isEmpty then throw (IO.userError "Provide a module list")
  let mut deps : Array Import := #[]
  let mut newDecls : Std.HashMap Name ConstantInfo := {}
  let mut tot := 0
  let mut copies := 0
  let mut skipped := 0
  for mod in mods do
    let file ← findOLean mod
    let parts ← readModuleDataParts #[file]
    let some (info, _) := parts[0]? | throw (IO.userError "empty module")
    for dep in info.imports do
      unless mods.contains dep.module || deps.any (fun m => m.module == dep.module) do
        deps := deps.push dep
    for ci in info.constants do
      if let .axiomInfo _ := ci then throw (IO.userError s!"unexpected axiom {ci.name}")
      if ci.isUnsafe || ci.isPartial then
        if ci.name.toString.endsWith "._unsafe_rec" then
          skipped := skipped+1
          continue
        throw (IO.userError s!"unsafe/partial {ci.name}")
      if ci.getUsedConstantsAsSet.contains `sorryAx then throw (IO.userError s!"sorry in {ci.name}")
      if let some ci' := newDecls[ci.name]? then
        if let .thmInfo ti := ci then
          if let .thmInfo ti' := ci' then
            if ti.type == ti'.type && ti.levelParams == ti'.levelParams && ti.all == ti'.all then
              copies := copies + 1
              continue
        throw (IO.userError s!"duplicate {ci.name}")
      newDecls := newDecls.insert ci.name ci
      tot := tot + 1
  IO.println s!"Skipped {skipped} compiler recursors. Shared {copies} theorem copies. Loaded {tot} declarations from {mods.length} modules, external imports {deps.toList.map (·.module)}"
  let env ← importModules deps {}
  for d in newDecls.keys do
    if env.contains d then throw (IO.userError s!"pre-imported {d}")
  discard <| env.replay newDecls
  IO.println s!"Kernel replay complete for {newDecls.size} declarations."



