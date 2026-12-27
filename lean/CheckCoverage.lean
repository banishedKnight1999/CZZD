import SU8.PhysicalCoverage

/-! A compact, standalone review of the statements. This file imports
only the dependency graph of the physical coverage theorem. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit

example : SU8.CenterBridge.OutsideCover SU8.AxisTheorem.generators :=
  SU8.Coverage.outside

example (U : Matrix (Fin 8) (Fin 8) ℂ) :
    (∃ p : (Fin 4 → Sphere 3) × (Fin 13 → Sphere 2) × (Fin 25 → Sphere 1),
     (physical (fields p)).submatrix index.symm index.symm = U) ↔
    Uᴴ * U = 1 ∧ U.det = 1 := matrix8_exact U

example : Continuous nativeSU ∧ Function.Surjective nativeSU := physical_coverage
example (U : Gate) (h : U ∈ SU T) : ∃ x : QIS63, decode x = U := SU8.Coverage.eight U h

#print SU8.ExteriorPhase.ExactOutside
#print SU8.ExteriorPhase.Left
#print SU8.ExteriorPhase.Right
#print SU8.Coverage.boundaries
#print SU8.Coverage.eight
#print SU8.PhysicalAudit.Domain
#print SU8.PhysicalAudit.physical
#print SU8.PhysicalAudit.matrix8
#check SU8.PhysicalAudit.indexing
#check SU8.PhysicalAudit.matrix8_exact
#check SU8.PhysicalAudit.physical_coverage
#print axioms SU8.Coverage.boundaries
#print axioms SU8.Coverage.outside
#print axioms SU8.Coverage.eight
#print axioms SU8.Coverage.surjective
#print axioms SU8.PhysicalAudit.matrix8_exact
#print axioms SU8.PhysicalAudit.physical_coverage
