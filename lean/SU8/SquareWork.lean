import SU8.SquareIteration
import SU8.NewtonStage

/-! Use one exponent search, then logarithmically many integer
Newton updates and a last multiplication and comparison. -/
open SU8.Newton
namespace SU8.IntegerNewton
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {w a g k : ℕ}
open SU8.Circuit
variable {S : Stage} {x y : Val S ℕ} {v t : S.Shape → ℕ}

theorem seed_cost (h : N S x) (u : Linear S v) :
    N S (fun i a => seed (v i) (x i a)) := by
  apply test_span (f:=fun i a j => decide (j*j < x i a)) u
  intro k r b g
  exact (g.mul g).lt (h.lift k r)

theorem update_cost (h : N S x) (g : N S y) :
    N S (fun i a => update (x i a) (y i a)) := by
  have t := (g.add (h.div g)).div (N.const S 2)
  apply (N.ite (g.le t) g t).congr
  intro i a
  simp only [decide_eq_true_eq,update,min_def]

theorem iteration_cost (h : N S x) (u : Linear S v) (m : Short S t) :
    N S (fun i a => SU8.IntegerNewton.iterate (v i) (x i a) (t i)) := by
  let f (i : S.Shape) (j : ℕ) (a : S.In i) := SU8.IntegerNewton.iterate (v i) (x i a) j
  let r : State S := ⟨fun i j => register (f i j),fun i j a => (f i j a,0)⟩
  have q := seed_cost h u
  have d : N (loop S t r) (fun i => f i.1 i.2) :=
    (q.lift t r).smaller (fun _ _ => decreasing _ _ _) (current S t r)
      (fun w => Uniform.reader Program.Frame.first w (fun _ _ => rfl))
  have a := update_cost (h.lift t r) d
  have l := execute_loop (r:=r) m
    ⟨q.build,q.program,Uniform.lit S 0⟩ ⟨a.build,a.program,Uniform.lit _ 0⟩
  exact q.smaller (fun i a => decreasing _ _ _) l.1 (fun _ => l.2.1)

theorem compute_cost (h : N S x) (u : Linear S v) :
    N S (fun i a => compute (v i) (x i a)) := by
  have e := iteration_cost h u u.succ.rounds
  have b := N.ite ((e.mul e).le h) e (e.sub (N.const S 1))
  apply (N.ite (h.eq (N.const S 0)) (N.const S 0) b).congr
  intro i a
  simp only [compute,correct,decide_eq_true_eq,rounds,SU8.Division.rounds]

end SU8.IntegerNewton
