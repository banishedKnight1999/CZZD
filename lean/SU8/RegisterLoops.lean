import SU8.IterationStage

/-! A bounded loop is a single expression with two simultaneous updates. Both the
iteration count and the body have fixed programs. -/
open SU8.Program SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 1000000

variable {S : Stage} {a b d : Val S ℕ} {c : Val S Bool}
def PairProgram (S : Stage) (z : Val S (ℕ × ℕ)) :=
  Uniform S (fun i x => (z i x).1) ∧ Uniform S (fun i x => (z i x).2)

variable {k : S.Shape → ℕ} {r : State S}

def beginPair (r : State S) : Val S (ℕ × ℕ) := fun i => r.pair i 0
def nextPair (k : S.Shape → ℕ) (r : State S) : Val (loop S k r) (ℕ × ℕ) :=
  fun j => r.pair j.1 (j.2.val+1)

theorem programs_loop (h : Short S k)
    (init : PairProgram S (beginPair r))
    (step : PairProgram (loop S k r) (nextPair k r)) :
    PairProgram S (fun i => r.pair i (k i)) := by
  obtain ⟨C,u⟩ := h.bound
  obtain ⟨m,A,v⟩ := h.program
  obtain ⟨⟨a,B,w⟩,⟨b,D,z⟩⟩ := init
  obtain ⟨⟨f,E,y⟩,⟨g,F,t⟩⟩ := step
  let M := A+B+C+D+E+F
  have go (i : S.Shape) (x : S.In i) (q : ℕ) (hq : M ≤ q) :
      let l : Limits := ⟨S.bits i,q⟩
      let s := S.read i x
      steps (fun j d => f.eval l (frame s j d)) (fun j d => g.eval l (frame s j d))
        (a.eval l s,b.eval l s) (min (m.eval l s) l.count) = r.pair i (k i) x := by
    dsimp only
    unfold M at hq
    have m' : k i ≤ (⟨S.bits i,q⟩ : Limits).count :=
      (u i).trans (Nat.mul_le_mul_right _ (show C ≤ q by omega))
    rw [v i x q (by omega),min_eq_left m']
    generalize hv : k i = n
    have bound : n ≤ k i := le_of_eq hv.symm
    clear hv
    induction n with
    | zero =>
      rw [steps,w i x q (by omega),z i x q (by omega)]
      rfl
    | succ j ih =>
      rw [steps,ih (by omega)]
      let a : (loop S k r).Shape := ⟨i,j,bound⟩
      exact Prod.ext (y a x q (by omega)) (t a x q (by omega))
  constructor
  · refine ⟨.repeat false m a b f g,M,fun i x q hq => ?_⟩
    rw [Tree.eval]
    exact congrArg Prod.fst (go i x q hq)
  refine ⟨.repeat true m a b f g,M,fun i x q hq => ?_⟩
  rw [Tree.eval]
  exact congrArg Prod.snd (go i x q hq)

theorem execute_loop (h : Short S k)
    (init : Can S (fun i => r i 0) ∧ PairProgram S (beginPair r))
    (step : Can (loop S k r) (fun j => r j.1 (j.2.val+1)) ∧
      PairProgram (loop S k r) (nextPair k r)) :
    Can S (fun i => r i (k i)) ∧ PairProgram S (fun i => r.pair i (k i)) :=
  ⟨iterate (r:=r) h init.1 step.1,programs_loop h init.2 step.2⟩

end SU8.Circuit
