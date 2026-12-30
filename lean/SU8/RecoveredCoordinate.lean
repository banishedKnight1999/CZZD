import SU8.MatrixMinors

/-! Recover the second coordinate by the paper's ratio of
adjugate entries at the first accepted projection root. The entries
are computed from the same integer tables as the sign test. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open SU8.Reply SU8.ProxyProgram SU8.PaperTests SU8.ExactTables
open Polynomial
attribute [local irreducible] program source

abbrev Samples := Points problem8
abbrev live := online problem8

def digits (d : Samples) := prec d.1
def rawInput (d : Samples) := sourceIn d.1 d.2
def v (d : Samples) := vector (digits d) (rawInput d)
def target (d : Samples) := ProxyProgram.V (digits d) (rawInput d)
def equationsAt (d : Samples) := equations (v d)
def root (d : Samples) := rootAt d.1 d.2
def slope (d : Samples) := frameAt d.1 d.2
def adj (j : Fin 3) (d : Samples) := (item (equationsAt d) j).eval (root d)
def second (d : Samples) := adj 1 d / adj 0 d

theorem first : Reg live root := root_register
theorem output_slope : Reg live slope := frame_register
theorem vector_int (j : Index) : Reg live (fun d => (v d j:ℝ)) := (raw_vector j).real

theorem coeff_cost (q : (BitCost.Symbols Index)[X]) :
    Form live (fun d => (q.map (applyAt (v d))).map (Int.castRingHom ℝ)) := by
  have h := symbolic (x:=fun i x => vector (prec i) (sourceIn i x)) raw_vector q
  refine ⟨⟨q.natDegree,fun _ => natDegree_map_le.trans natDegree_map_le⟩,fun j => ?_⟩
  apply online_iff.mpr
  simp only [coeff_map,Int.coe_castRingHom]
  apply (h.coeff j).real.congr
  intro i x;rw [coeff_map];rfl

theorem adj_cost (j : Fin 3) : Reg live (adj j) := by
  apply ((coeff_cost (IntegralResidual.entry program.polars j)).evaluate first).congr
  intro d
  rw [IntegralResidual.change_entry,IntegralResidual.change_entry]
  rfl

theorem second_cost : Reg live second := (adj_cost 1).div (adj_cost 0)

theorem slope_pos (d : Samples) : 0 < slope d := Compiler.parameter_positive _

end SU8.CompilerRun
