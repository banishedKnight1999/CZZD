import SU8.ShiftMinors

/-! A fixed list of sixteen algebraic candidates suffices.
The chosen index is tested by comparisons, including ties. -/
open SU8.Reconstruct SU8.SignTable SU8.CompilerRun SU8.Circuit SU8.CompiledCartan
open scoped ComplexConjugate
noncomputable section
namespace SU8.RegularShift
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {δ : ℝ} {i j : Fin 16}
variable {D : Type} {F : Domain D} {q : D → ℝ} {z : D → Triple}
variable {x y : D → Circle}

theorem abs_cost (h : Reg F q) : Reg F (fun d => |q d|) := by
  apply (Reg.branch ((Reg.zero F).le h) h h.neg).congr
  intro d
  split
  · exact (abs_of_nonneg (by assumption)).symm
  · exact (abs_of_neg (by linarith)).symm

theorem parameter_cost (a : Reg F q) (i : Fin 16) :
    Reg F (fun d => parameter (q d) i) := by
  have h : Reg F (fun _ => (16:ℝ)) := by simpa using Reg.nat F 16
  exact a.mul ((Reg.one F).add ((Reg.nat F i.val).div h))

theorem point_cost (a : Reg F q) : Ok F (fun d => rationalPoint (q d)) :=
  Ok.subtype (Ok.complex (((Reg.one F).sub (a.pow 2)).div ((Reg.one F).add (a.pow 2)))
    (((Reg.two F).mul a).div ((Reg.one F).add (a.pow 2))))

theorem power_cost (h : Ok F x) (n : ℕ) : Ok F (fun d => power (x d) n) :=
  Ok.subtype (h.val.pow n)

theorem trial_cost (a : Reg F q) (u : Ok F z) (i : Fin 16) :
    Ok F (fun d => trial (q d) (z d) i) :=
  Ok.array fun j => (u.entry j).timesC
    (power_cost (point_cost (parameter_cost a i)) (frequency j))

theorem combine_cost (a : Ok F x) (b : Ok F y) (m : Bool) :
    Ok F (fun d => combine (x d) (y d) m) := by
  cases m
  · exact a.timesC b
  exact b.timesC a.flipC

theorem component_cost (a : Ok F x) (b : Bool) :
    Ok F (fun d => component (x d) b) := by
  cases b
  · exact a
  exact (show Ok F (fun _ => imaginary) from Ok.subtype (Ok.I F)).timesC a

theorem factor_cost (a : Ok F z) (k : Check) :
    Ok F (fun d => factor (z d) k) := by
  rcases k with j|⟨j,b,c⟩
  · exact power_cost (a.entry j) 2
  exact component_cost (combine_cost (a.entry (low j)) (a.entry (high j)) b) c

theorem accepts_cost (a : Reg F q) (u : Ok F z) :
    Test F (fun d => Accepts (q d) (z d)) := by
  have h : Reg F (fun _ => (128:ℝ)) := by simpa using Reg.nat F 128
  exact Test.univ (w:=fun k d => q d/128 ≤ |(factor (z d) k).val.im|)
    fun k => (a.div h).le (abs_cost (factor_cost u k).val.im)

theorem choice_cost (a : Reg F q) (u : Ok F z) (s : ∀ d, Scale (q d)) (i : Fin 16) :
    Test F (fun d => choice (q d) (s d) (z d) = i) := by
  have k (j : Fin 16) := accepts_cost a (trial_cost a u j)
  exact ((k i).and (Test.univ (w:=fun j d => Accepts (q d) (trial (q d) (z d) j) → i ≤ j)
    fun j => (k j).imp (Test.const F _))).congr fun d => (choice_eq (s d) (z d) i).symm

theorem shifted_cost (a : Reg F q) (u : Ok F z) (s : ∀ d, Scale (q d)) :
    Ok F (fun d => shifted (q d) (s d) (z d)) :=
  Ok.select (y:=fun j d => trial (q d) (z d) j) (choice_cost a u s) (trial_cost a u)

end SU8.RegularShift
