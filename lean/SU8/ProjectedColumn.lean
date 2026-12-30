import SU8.ComputedCubic

/-! Compute the normalized projection and the common quaternion
of the two real planes, including when a rotated coefficient vanishes. -/
open Matrix SU8.Junction SU8.RightAlignment SU8.Fiber SU8.Cartan SU8.Word SU8.Reconstruct
open SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.InputCubic
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {D : Type} {F : Domain D} {s u d : D → Col}

theorem weighted_cost (x : Ok F s) (y : Ok F u) (z : Ok F d) :
    Ok F (fun i => weighted (s i) (u i) (d i)) := by
  have v := cof_cost x z
  apply Ok.array
  intro j
  apply ((v.entry j).mul (y.entry j)).congr
  intro i
  fin_cases j <;> simp [cof,weighted] <;> ring

theorem residual_cost (x : Ok F s) (v : Ok F u) :
    Ok F (fun i => residual (s i) (u i)) :=
  Ok.array fun j => (v.entry j).sub ((x.entry j).mul (RealBasis.dot_cost x v).ok)

variable {S U E : Samples → Col}

theorem projected_cost (x : Ok live S) (y : Ok live U) (z : Ok live E) :
    Ok live (fun i => projected (S i) (U i) (E i)) :=
  RegularShift.normalize_cost (residual_cost x (weighted_cost x y z))

theorem shared_cost (x : Ok live S) (y : Ok live U) (z : Ok live E) :
    Ok live (fun i => shared (S i) (U i) (E i)) := by
  have v := weighted_cost x y z
  have w := projected_cost x y z
  have p := residual_cost x v
  have l := live_sqrt (RealBasis.dot_cost p p)
  have r := ((((z.entry 0).mul (z.entry 1)).mul (z.entry 2)).mul (z.entry 3)).real
  have b := RealBasis.dot_cost x v
  exact Ok.array fun j =>
    (((l.pow 2).sub (r.pow 2)).ok.mul ((x.entry j).mul (y.entry j))).sub
      (b.ok.mul (((l.ok.mul (w.entry j)).mul (y.entry j)).sub
        ((r.ok.mul (x.entry j)).mul (z.entry j))))

theorem rowQ_cost (x : Ok F s) : Ok F (fun i => rowQ (s i)) :=
  RegularShift.quaternion_cost (RegularShift.row_cost x)

end SU8.InputCubic
