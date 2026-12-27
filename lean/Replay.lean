import Lean
import Lean.Replay

/-! Recheck the coverage dependency graph without the project environment.
Invoke after building SU8.PhysicalCoverage. Lean's replay API checks safe
total declarations in a fresh environment with the external imports only. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{ module := `SU8.PhysicalCoverage }] {} 0
  let mut external := #[]
  let mut mods := 0
  let mut compiled := 0
  let mut names : Std.HashMap Name ConstantInfo := {}
  for m in src.header.moduleNames, d in src.header.moduleData do
    if m.getRoot == `SU8 then
      mods := mods + 1
      for i in d.imports do
        if i.module.getRoot != `SU8 && !(external.any fun (j : Import) => i.module == j.module) then
          external := external.push i
      for ci in d.constants do
        if ci.isUnsafe || ci.isPartial then
          if ci.isTheorem then
            throw (IO.userError s!"Unsupported declaration {ci.name}")
          compiled := compiled + 1
          continue
        if let .axiomInfo _ := ci then throw (IO.userError s!"Local postulate {ci.name}")
        names := names.insert ci.name ci
  IO.println s!"Excluded {compiled} unsafe or partial non-theorem constants as in Lean.Environment.replay"
  let base ← importModules external {} 0
  for m in base.header.moduleNames do
    if m.getRoot == `SU8 then throw (IO.userError s!"Project module in base {m}")
  let mut fresh := 0
  let mut thms := 0
  for (n,ci) in names.toList do
    if !(base.contains n) then
      fresh := fresh + 1
      if ci.isTheorem then thms := thms + 1
  IO.println s!"Replaying {fresh} declarations from {mods} SU8 modules, including {thms} theorem constants"
  let newEnv ← Lean.Environment.replay names base
  for (n,_) in names.toList do
    if !(newEnv.contains n) then throw (IO.userError s!"Missing {n}")
  for n in [`SU8.Coverage.outside, `SU8.Coverage.boundaries,
            `SU8.Coverage.eight, `SU8.PhysicalAudit.matrix8_exact,
            `SU8.PhysicalAudit.physical_coverage] do
    if base.contains n || !(newEnv.contains n) then throw (IO.userError s!"Missing replay {n}")
    IO.println s!"PASS {n}"

