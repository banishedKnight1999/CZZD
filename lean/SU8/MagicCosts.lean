import SU8.BellFactor

/-! Coordinate costs for the Bell basis, the Pauli matrices
and the two-qubit interactions. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.CompiledCartan
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

open SU8.OrderedBasis SU8.Cartan SU8.Word SU8.Reconstruct SU8.Circuit
open scoped Kronecker
variable {W : M4} {d : Vec}
theorem base_cost {D : Type} (F : Domain D) : Ok F (fun _ => base) := by
  apply Ok.matrix
  rintro ⟨i,j⟩ k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact Ok.one F ℂ | exact Ok.zero F ℂ | exact (Ok.one F ℂ).neg |
      exact Ok.I F | exact (Ok.I F).neg

theorem magic_cost : Ok live (fun _ => magic) :=
  (base_cost live).scale ((live_sqrt (Reg.two live)).div (Reg.two live)).cx

theorem toBell_cost {T : Samples → Pair} (u : Ok live T) :
    Ok live (fun d => toBell (T d)) :=
  (magic_cost.adj.matMul u).matMul magic_cost

theorem toPair_cost {X : Samples → M4} (u : Ok live X) :
    Ok live (fun d => toPair (X d)) :=
  (magic_cost.matMul u).matMul magic_cost.adj

variable {D : Type} {F : Domain D}

theorem x_cost (F : Domain D) : Ok F (fun _ => pauliX) := by
  apply Ok.matrix
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact Ok.one F ℂ | exact Ok.zero F ℂ

theorem y_cost (F : Domain D) : Ok F (fun _ => pauliY) := by
  apply Ok.matrix
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact Ok.zero F ℂ | exact Ok.I F | exact (Ok.I F).neg

theorem z_cost (F : Domain D) : Ok F (fun _ => pauliZ) := by
  apply Ok.matrix
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact Ok.one F ℂ | exact Ok.zero F ℂ | exact (Ok.one F ℂ).neg

theorem interaction_cost {S : D → Single} {z : D → Circle} (a : Ok F S) (b : Ok F z) :
    Ok F (fun j => interaction (S j) (z j)) :=
  ((Ok.one F Pair).scale b.val.re.cx).add ((a.kron a).scale (b.val.im.cx.mul (Ok.I F)))

theorem central_cost {x y z : D → Circle} (a : Ok F x) (b : Ok F y) (c : Ok F z) :
    Ok F (fun j => central (x j) (y j) (z j)) :=
  ((interaction_cost (x_cost F) a).mul (interaction_cost (y_cost F) b)).mul
    (interaction_cost (z_cost F) c)

end SU8.CompiledCartan
