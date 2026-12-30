import SU8.ProjectedColumn
import SU8.AxisPlane
import SU8.LeftConjugate

/-! Computable circle and basis coordinates, with a fixed
value at zero for the otherwise free argument. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {D : Type} {F : Domain D} {x y : D → Circle} {V W : D → Single}

theorem Ok.basis (a : Ok F x) (b : Ok F y) :
    Ok F (fun d => Reconstruct.basis (x d) (y d)) := a.rotZ.mul b.rotY.frame

theorem Ok.pauliZ (F : Domain D) : Ok F (fun _ => Cartan.pauliZ) := by
  apply Ok.matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact Ok.one F ℂ
  · exact Ok.zero F ℂ
  · exact Ok.zero F ℂ
  exact (Ok.one F ℂ).neg

theorem Ok.cov (a : Ok F V) (b : Ok F W) : Ok F (fun d => RightLayers.cov (V d) (W d)) :=
  (a.adj.mul b).mul a

theorem Ok.orient (a : Ok F x) (b : Ok F y) :
    Ok F (fun d => Reconstruct.basis (x d) (y d) * Cartan.pauliZ * (Reconstruct.basis (x d) (y d))ᴴ) :=
  ((a.basis b).mul (Ok.pauliZ F)).mul (a.basis b).adj

variable {a : Samples → ℂ}

theorem Ok.modulus (h : Ok live a) : Reg live (fun d => ‖a d‖) := by
  apply (live_sqrt h.ns).congr
  intro d
  rw [← Complex.sq_norm,Real.sqrt_sq (norm_nonneg _)]

theorem Ok.argument (h : Ok live a) : Ok live (fun d => Reconstruct.argument (a d)) := by
  classical
  apply Ok.subtype
  apply (Ok.branch (h.eq (Ok.zero live ℂ)) (Ok.one live ℂ)
    (h.mul h.modulus.cx.cinv)).congr
  intro d
  by_cases b : a d = 0 <;> simp [Reconstruct.argument,b,Reconstruct.oneC,div_eq_mul_inv]

end SU8.SignTable
