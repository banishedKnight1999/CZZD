import SU8
import Lean.Util.CollectAxioms

/-! Main statements and proof dependencies of the binary compiler. -/

#check SU8.PhysicalAudit.matrix8_exact
#check SU8.PhysicalAudit.physical_coverage
#check SU8.ExactTables.ready
#check SU8.ExactTables.analytic_branches
#check SU8.ExactTables.full_degree
#check SU8.ExactTables.physical
#check SU8.ExactTables.primitive_selection
#check SU8.EndToEnd.theorem2_bit
#check SU8.EndToEnd.checker_sound
#print SU8.EndToEnd.Measured
#print SU8.EndToEnd.Verified
#print SU8.EndToEnd.Optimal
#print axioms SU8.PhysicalAudit.matrix8_exact
#print axioms SU8.EndToEnd.theorem2_bit
#print axioms SU8.EndToEnd.checker_sound

open Lean

run_cmd do
  let env ← getEnv
  let entry := `SU8.EndToEnd.theorem2_bit
  let (_, proof) := ((CollectAxioms.collect entry).run env).run {}
  for n in [`SU8.Reply.certified_proxy, `SU8.PaperInput.divEven_eq,
            `SU8.ExactTables.Line.agrees, `SU8.ExactTables.Line.coherent,
            `SU8.Holomorphic.Three.resultants, `SU8.Exceptional.Data.analytic_models,
            `SU8.ExactTables.Line.germs, `SU8.ExactTables.branches,
            `SU8.ExactTables.physical, `SU8.ExactTables.frames,
            `SU8.Algorithm.exact_degree, `SU8.Algorithm.interpolation,
            `SU8.Algorithm.recover, `SU8.RootFamily.uniform,
            `SU8.RootIsolation.Data.isolation, `SU8.ExactTables.primitive_selection,
            `SU8.RootScan.ordered, `SU8.Circuit.Poly.ordered,
            `SU8.CompilerRun.scan_trace, `SU8.Emission.exactValues_cost,
            `SU8.Rounding.rounded_distance, `SU8.IntegerVerifier.computed_eq,
            `SU8.IntegerNewton.compute_cost, `SU8.OutputCost.certificate_exact,
            `SU8.BinaryTransform.multiply, `SU8.BitNetwork.Quasi.fast_prod,
            `SU8.BitNetwork.Quasi.division, `SU8.CommonDivisor.half_gcd,
            `SU8.CommonDivisor.gcdSheet_quasi, `SU8.WireFormat.read_write,
            `SU8.WireFormat.optimal, `SU8.EndToEnd.fixed_plan,
            `SU8.Generator.makes, `SU8.EndToEnd.exact_run,
            `SU8.EndToEnd.checker_complete, `SU8.RAM.program_exec,
            `SU8.BitRAM.bit_exec, `SU8.BitRAM.paid, `SU8.BitRAM.finite_control,
            `SU8.BitRAM.Returns.halts, `SU8.BitRAM.Halts.unique,
            `SU8.BitRAM.Halts.stable] do
    unless proof.visited.contains n do
      throwError "Missing dependency {n}"
  for n in [`SU8.Encoding.selectWord, `SU8.Encoding.theorem2_accuracy,
            `SU8.BitCost.bisect, `SU8.Compiler.search_cost,
            `SU8.Compiler.theorem2_ordered, `SU8.Compiler.theorem2_reduction,
            `SU8.PaperRun.theorem2_checked, `SU8.LegacySelection.deterministic] do
    unless env.contains n && !proof.visited.contains n do
      throwError "Unexpected or unknown dependency {n}"
  logInfo m!"Checked the proof dependencies of {entry}"
