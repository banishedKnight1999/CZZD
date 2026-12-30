import SU8.ProducedWord

/-! Tie the selected basis to the first passing disk of the
computed interpolant, not to a root supplied by the caller. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open SU8.Reply SU8.IsolationDisk SU8.ExactTables SU8.GridInterpolant
open SU8.Refinement SU8.Compiler SU8.PolynomialProgram
attribute [local irreducible] program source

def scanTrace (d : Samples) :=
  let p := digits d
  let R := rawInput d
  let s := source p R
  let q := primitivePoly p R
  let l := primitiveList p R
  q.natDegree = 294 ∧ q.IsPrimitive ∧ 0 < q.leadingCoeff ∧
    equation s = Polynomial.C (Interpolant.factor (equation s)) * q ∧
    Complete q l (label q) ∧
    l.length ≤ 294 ∧ (centres l).length ≤ 294 ∧
    ProxyProgram.selected program p R l = some (chosen d.1 d.2).centre ∧
    Accurate (chosen d.1 d.2).centre (root d) ∧ First (target d) s (root d) ∧
    0 < slope d ∧ chart (slope d) = root d ∧ Fits (target d) (slope d) (axis d)

theorem scan_trace (d : Samples) : scanTrace d := by
  obtain ⟨U,hu,h⟩ := d.2.property.2
  have inp : ‖asMatrix (rawInput d)-U‖ ≤ 1/2^(digits d+37) := h
  have co := primitive_complete hu inp
  have hd := (primitive_data hu inp).degree
  have v := (chosen_spec d.1 d.2).choose_spec
  obtain ⟨len,z,t,f,_⟩ := primitive_selection hu inp
  have u : (chosen d.1 d.2).centre = t :=
    pickDisk_eq (p:=projected d.1 d.2) (q:=residual d.1 d.2) (n:=294) (v:=working d.1)
      (r:=k program) (C:=ProxyProgram.precision program) f
  exact ⟨hd,Interpolant.oriented_primitive _,Interpolant.oriented_positive (data_spec hu inp).nonzero,
    Interpolant.factor_eq _,co,(disk_count co (primitive_data hu inp).nonzero).trans_eq hd,len,
    by rw [u];exact f,
    v.1,v.2.1,v.2.2.1,v.2.2.2,fits d⟩

end SU8.CompilerRun
