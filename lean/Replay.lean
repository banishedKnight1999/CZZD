import Lean
import Lean.Replay

/-! Replay the declarations in SU8 against the external imports alone. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{ module := `SU8 }] {} 0
  let mut external := #[]
  let mut mods := 0
  let mut compiled := 0
  let mut names : Std.HashMap Name ConstantInfo := {}
  let mut normalized : Std.HashMap Name Name := {}
  for m in src.header.moduleNames, d in src.header.moduleData do
    if m.getRoot == `SU8 then
      mods := mods + 1
      for i in d.imports do
        if i.module.getRoot != `SU8 && !(external.any fun (j : Import) => i.module == j.module) then
          external := external.push i
      for ci in d.constants do
        if ci.isUnsafe || ci.isPartial then
          if ci.isTheorem then throw (IO.userError s!"Unsupported theorem {ci.name}")
          compiled := compiled + 1
          continue
        if let .axiomInfo _ := ci then throw (IO.userError s!"Local postulate {ci.name}")
        let key := privateToUserName ci.name
        if let some other := normalized[key]? then
          if other != ci.name then
            throw (IO.userError s!"Conflicting declarations {other} and {ci.name}")
        normalized := normalized.insert key ci.name
        names := names.insert ci.name ci
  IO.println s!"Excluded {compiled} unsafe or partial non-theorem constants"
  let base ← importModules external {} 0
  for m in base.header.moduleNames do
    if m.getRoot == `SU8 then throw (IO.userError s!"Project module in base {m}")
  let mut fresh := 0
  let mut thms := 0
  for (n,ci) in names.toList do
    if !base.contains n then
      fresh := fresh + 1
      if ci.isTheorem then thms := thms + 1
  IO.println s!"Replaying {fresh} declarations from {mods} SU8 modules, including {thms} theorem constants"
  let checked ← Lean.Environment.replay names base
  for (n,_) in names.toList do
    unless checked.contains n do throw (IO.userError s!"Missing {n}")
  for n in [`SU8.Coverage.outside, `SU8.Coverage.boundaries, `SU8.Coverage.eight,
            `SU8.PhysicalAudit.matrix8_exact, `SU8.PhysicalAudit.physical_coverage,
            `SU8.ExactTables.ready, `SU8.ExactTables.analytic_branches,
            `SU8.ExactTables.full_degree, `SU8.ExactTables.physical,
            `SU8.ExactTables.primitive_selection, `SU8.RootIsolation.Data.isolation,
            `SU8.Rounding.rounded_distance, `SU8.WireFormat.optimal,
            `SU8.EndToEnd.checker_sound, `SU8.EndToEnd.theorem2_bit] do
    if base.contains n || !checked.contains n then throw (IO.userError s!"Missing replay {n}")
    IO.println s!"PASS {n}"
