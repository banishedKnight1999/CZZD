import SU8.DataStage
import SU8.FastIsolation
import SU8.ContentStage
import SU8.PrimitiveDisks

/-! Evaluation of both fixed symbolic polynomials on the integer
coordinates computed from the saved input matrix. -/
open SU8.BitNetwork SU8.Reply SU8.ProxyProgram
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.Circuit
set_option maxHeartbeats 1350000
set_option maxRecDepth 10000

open Polynomial SU8.PolynomialProgram SU8.GridInterpolant
open SU8.ExactTables
attribute [local irreducible] program source

theorem symbolic {S : Stage} {ι : Type} {x : Val S (ι → ℤ)}
    (h : ∀ j, Z S (fun i y => x i y j)) (f : (BitCost.Symbols ι)[X]) :
    Poly S (fun i y => f.map (MvPolynomial.eval (x i y))) :=
  ⟨⟨f.natDegree,fun _ _ => natDegree_map_le⟩,
    fun j => (Z.run (y:=x) h (expr f j)).congr fun _ _ => spec _ _ _⟩

def cleared : Val problem8 ℤ[X] := fun i x => equation (source (prec i) (sourceIn i x))
def projected : Val problem8 ℤ[X] := fun i x => primitivePoly (prec i) (sourceIn i x)
def residual : Val problem8 ℤ[X] := fun i x =>
  signInput program (ProxyProgram.vector (prec i) (sourceIn i x))
def working : problem8.Shape → ℕ := fun i => ExactTables.height (prec i)

theorem working_linear : Linear problem8 working :=
  ((prec_linear.mul 32).add (Linear.const problem8 1792)).mul (H program)

theorem cleared_poly : Poly problem8 cleared := by
  let v : Val problem8 (Index → ℤ) := fun i x => ProxyProgram.vector (prec i) (sourceIn i x)
  have a : cleared = fun i x => (P program).map (MvPolynomial.eval (v i x)) := by
    funext i x
    obtain ⟨U,hu,h⟩ := x.property.2
    exact (paired program (ready hu h).2.1).1.symm
  rw [a]
  exact symbolic (x:=v) raw_vector (P program)

theorem projected_poly : Poly problem8 projected := by
  apply cleared_poly.oriented (n:=294)
  · intro i x
    obtain ⟨U,hu,h⟩ := x.property.2
    exact (data_spec hu h).degree
  intro i x
  obtain ⟨U,hu,h⟩ := x.property.2
  exact (data_spec hu h).nonzero

theorem residual_poly : Poly problem8 residual :=
  symbolic (x:=fun i x => ProxyProgram.vector (prec i) (sourceIn i x)) raw_vector (F program)

theorem projected_data (i : problem8.Shape) (x : problem8.In i) :
    RootIsolation.Data 294 (working i) (projected i x) := by
  obtain ⟨U,hu,h⟩ := x.property.2
  exact primitive_data hu h

theorem projected_outputs {l : problem8.Shape → ℕ} (h : Linear problem8 l) :
    Can problem8 (output problem8 projected 294 working l 294) :=
  projected_poly.output working_linear h 294 294

end SU8.Circuit
