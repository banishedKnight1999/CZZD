import SU8.AxialFormula

/-! Real coordinate tests for the fixed line, tangent plane
and signed planar rotation. -/
open Matrix SU8.Fiber SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
namespace SU8.QuaternionLift
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.RealBasis SU8.Cartan SU8.MarkCartan SU8.Word SU8.Reconstruct
open scoped Kronecker
variable {x y z n u : V 3} {r : Rv} {L : R3}
variable {D : Type} {F : Domain D}

theorem mv_cost {m n : ℕ} {A : D → Matrix (Fin m) (Fin n) ℝ} {x : D → V n}
    (a : Ok F A) (b : Ok F x) : Ok F (fun d => A d *ᵥ x d) :=
  Ok.array fun i => (dot_cost (Ok.array fun j => a.cell i j) b).ok

theorem cross_cost {x y : D → V 3} (a : Ok F x) (b : Ok F y) :
    Ok F (fun d => cross (x d) (y d)) := by
  apply Ok.array
  intro i
  have t (i j : Fin 3) := ((a.entry i).mul (b.entry j)).sub ((a.entry j).mul (b.entry i))
  fin_cases i
  · exact t 1 2
  · exact t 2 0
  exact t 0 1

variable {X : Samples → R3} {w : Samples → V 3}

theorem axis_cost (u : Ok live X) (h : ∀ d, Active (FixedSpace (X d))) :
    Ok live (fun d => axis (X d) (h d)) := by
  apply select_cost (h:=fun d => fixed_space (X d)) (g:=h)
  intro J G e y t v
  exact (mv_cost (u.pull t) v).eq v

theorem tangent_cost (u : Ok live w) : Ok live (fun d => tangent (w d)) := by
  apply select_cost (h:=fun d => normal_space (w d)) (g:=fun d => normal_active (w d))
  intro J G e y t v
  exact (dot_cost (u.pull t) v).eq (Reg.zero G)

theorem cos_cost (a : Ok live X) (u : Ok live w) :
    Reg live (fun d => cosTurn (X d) (w d)) :=
  dot_cost (tangent_cost u) (mv_cost a (tangent_cost u))

theorem sin_cost (a : Ok live X) (u : Ok live w) :
    Reg live (fun d => sinTurn (X d) (w d)) :=
  dot_cost (cross_cost u (tangent_cost u)) (mv_cost a (tangent_cost u))

end SU8.QuaternionLift
