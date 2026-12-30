import SU8.ChoiceStage
import SU8.IntegerStage

/-! The same width and price bounds must work at every iteration.
The additional inputs of an inner stage are exactly the registers
produced by the preceding iteration. -/
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

structure State (S : Stage) where
  regs : (i : S.Shape) → ℕ → Bank (S.In i)
  pair : (i : S.Shape) → ℕ → S.In i → ℕ × ℕ

instance : CoeFun (State S) (fun _ => (i : S.Shape) → ℕ → Bank (S.In i)) :=
  ⟨State.regs⟩

def loop (S : Stage) (k : S.Shape → ℕ) (r : State S) : Stage where
  Shape := Σ i, Fin (k i)
  In j := S.In j.1
  bits j := S.bits j.1
  pos j := S.pos j.1
  base j := S.base j.1 ∪ r j.1 j.2
  Key := Program.Frame S.Key
  read j x := Program.frame (S.read j.1 x) j.2 (r.pair j.1 j.2 x)

structure Short (S : Stage) (k : S.Shape → ℕ) : Prop where
  bound : ∃ C, ∀ i, k i ≤ C*Division.rounds (S.bits i)
  program : Uniform S (fun i _ => k i)

variable {k : S.Shape → ℕ} {r : State S}

theorem Short.const (S : Stage) (k : ℕ) : Short S (fun _ => k) :=
  ⟨⟨k,fun _ => Nat.le_mul_of_pos_right _ (by unfold Division.rounds;omega)⟩,
    Uniform.lit S k⟩

theorem Uniform.lift (h : Uniform S a) (k : S.Shape → ℕ) (r : State S) :
    Uniform (loop S k r) (fun j => a j.1) := by
  obtain ⟨t,c,e⟩ := h
  refine ⟨t.map Program.Frame.source,c,fun j x m hm => ?_⟩
  exact (Program.Tree.renamed _ t Program.Frame.source (S.read j.1 x)
    ((loop S k r).read j x) (fun _ => rfl)).trans (e _ _ _ hm)

theorem Can.lift {v : Banks S} (h : Can S v) (k : S.Shape → ℕ) (r : State S) :
    Can (loop S k r) (fun j => v j.1) := by
  obtain ⟨f,g,b⟩ := h
  exact ⟨f,g,fun j s e => b j.1 s (join.mp e).1⟩

theorem current (S : Stage) (k : S.Shape → ℕ) (r : State S) :
    Can (loop S k r) (fun j => r j.1 j.2) :=
  Can.free fun _ => (join.mp (Feeds.refl _)).2

theorem N.lift (h : N S a) (k : S.Shape → ℕ) (r : State S) :
    N (loop S k r) (fun j => a j.1) := by
  obtain ⟨C,c,b⟩ := h.width
  exact ⟨⟨C,c,fun j => b j.1⟩,h.build.lift k r,h.program.lift k r⟩

theorem Z.lift (h : Z S z) (k : S.Shape → ℕ) (r : State S) :
    Z (loop S k r) (fun j => z j.1) := ⟨h.plus.lift k r,h.minus.lift k r⟩

theorem B.lift (h : B S c) (k : S.Shape → ℕ) (r : State S) :
    B (loop S k r) (fun j => c j.1) := ⟨h.build.lift k r,h.program.lift k r⟩

theorem iterate (h : Short S k) (init : Can S (fun i => r i 0))
    (step : Can (loop S k r) (fun j => r j.1 (j.2.val+1))) :
    Can S (fun i => r i (k i)) := by
  obtain ⟨C,hC⟩ := h.bound
  obtain ⟨f,p,b⟩ := init
  obtain ⟨g,q,e⟩ := step
  refine ⟨_,p.add (q.log.mul C),fun i s d => ?_⟩
  obtain ⟨t,l,a⟩ := b i s d
  have v : ∃ u, Run t (k i*g (S.bits i)) u ∧ Feeds u (r i (k i)) := by
    apply repeat_bank (P:=fun u j => Feeds u (r i j)) _ _ _ a
    intro w j hj m c
    exact e ⟨i,⟨j,hj⟩⟩ w (join.mpr ⟨d.mono (l.seq m),c⟩)
  obtain ⟨u,o,y⟩ := v
  have z := Nat.mul_le_mul_right (g (S.bits i)) (hC i)
  rw [mul_assoc] at z
  exact ⟨u,l.seq (o.pad z),y⟩

end SU8.Circuit
