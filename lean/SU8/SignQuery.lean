import SU8.IndexRecursion
import SU8.LogDerivative

/-! A polynomial sign sum over distinct real roots, evaluated
solely by signed division of real polynomials. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical
def query (p q : ℝ[X]) := ∑ x ∈ p.roots.toFinset, sgn (q.eval x)

theorem sturm (p q : ℝ[X]) : query p q = cIndex p (derivative p*q)/2 := by
  by_cases hp : p = 0
  · simp [hp,query,zero_cIndex]
  rw [eq_div_iff (by norm_num),mul_comm,query,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx =>
    (query_root hp ((mem_roots hp).mp (Multiset.mem_toFinset.mp hx)) q).symm

theorem one_step (p q r : ℝ[X]) :
    cIndex p q = descent (p*(q-p*r)) - cIndex (q-p*r) p := by
  rw [← reciprocity,add_sub_cancel_right,subtract]

end SU8.SignTable
