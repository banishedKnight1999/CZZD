import SU8.ShiftError

/-! Exact tests of the original quaternion and minors decide
whether to apply the adjustment. The precision is read from the input size. -/
open SU8.Reconstruct SU8.SignTable SU8.CompilerRun SU8.Circuit SU8.CompiledCartan
open scoped ComplexConjugate
noncomputable section
namespace SU8.RegularShift
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {δ : ℝ} {i j : Fin 16}
open Matrix SU8.Junction SU8.RightAlignment SU8.Cartan SU8.Word SU8.Fiber
open scoped Kronecker
variable {D : Type} {F : Domain D} {z : D → Triple} {p : D → Setting} {b : D → Factors}

theorem re_cost (u : Ok F z) : Ok F (fun d => reCol (z d)) := by
  have r (i : Fin 3) := (u.entry i).val.re
  have v (i : Fin 3) := (u.entry i).val.im
  apply Ok.array
  intro j
  fin_cases j
  · exact (((r 0).mul (r 1)).mul (r 2)).ok
  · exact (((r 0).neg.mul (v 1)).mul (v 2)).ok
  · exact (((r 1).neg.mul (v 2)).mul (v 0)).ok
  exact (((r 2).neg.mul (v 0)).mul (v 1)).ok

theorem im_cost (u : Ok F z) : Ok F (fun d => imCol (z d)) := by
  have r (i : Fin 3) := (u.entry i).val.re
  have v (i : Fin 3) := (u.entry i).val.im
  apply Ok.array
  intro j
  fin_cases j
  · exact (((v 0).mul (v 1)).mul (v 2)).ok
  · exact (((v 0).neg.mul (r 1)).mul (r 2)).ok
  · exact (((v 1).neg.mul (r 2)).mul (r 0)).ok
  exact (((v 2).neg.mul (r 0)).mul (r 1)).ok

theorem determinant_cost (a : Ok F z) (i j : Fin 4) :
    Reg F (fun d => determinant (z d) i j) := by
  have x := re_cost a
  have y := im_cost a
  exact (((x.entry i).mul (y.entry j)).sub ((y.entry i).mul (x.entry j))).real

theorem ready_test (a : Ok F p) : Test F (fun d => Ready (p d)) :=
  (Test.univ (w:=fun i d => (p d).1 i ≠ 0) (fun i => (a.fst.entry i).real.nonzero)).and
    (Test.univ (w:=fun i d => ∀ j, i ≠ j → determinant (p d).2 i j ≠ 0) fun i =>
      Test.univ (w:=fun j d => i ≠ j → determinant (p d).2 i j ≠ 0) fun j =>
        (Test.const F _).imp (determinant_cost a.snd i j).nonzero)

theorem prepared_cost (a : Ok F b) : Ok F (fun d => prepared (b d)) := by
  have t := data_cost a
  exact (components_cost (t.snd.snd.fst.mul t.fst)).pair t.snd.snd.snd.snd

theorem realize_cost (a : Ok F b) (g : Ok F p) :
    Ok F (fun d => realize (b d) (p d)) := by
  have t := data_cost a
  have u := t.snd.snd.fst
  have z := g.snd
  exact (((u.adj.mul (quaternion_cost g.fst)).kron t.snd.fst).mul
    (central_cost (z.entry 0) (z.entry 1) (z.entry 2))).mul (u.kron t.snd.snd.snd.fst)

theorem eta_cost : Reg live (fun d => Budget.eta (digits d)) := by
  have x : Reg live (fun d => (((2^digits d:ℕ):ℤ):ℝ)) :=
    (prec_linear.value.two_pow prec_linear (fun _ _ => le_rfl)).cast.real
  apply ((Reg.one live).div x).congr
  intro d;push_cast;rfl

theorem delta_cost : Reg live (fun d => delta (digits d)) := by
  apply eta_cost.div
  simpa using Reg.nat live 4194304

open scoped Classical in
theorem regularize_cost {b : Samples → Setting} (h : Ok live b) :
    Ok live (fun d => regularize (delta (digits d)) (delta_scale (digits d)) (b d)) :=
  Ok.branch (ready_test h) h ((adjusted_cost delta_cost h.fst).pair
    (shifted_cost delta_cost h.snd (fun d => delta_scale (digits d))))

end SU8.RegularShift
