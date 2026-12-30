import SU8.DivisorJoin

/-! Both recursive blocks use half the window. The discarded bits are never needed
in a subsequent call. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
variable {i j h w : ℕ} {t : Bus} {s : State} {M N : Block}
def combineBlocks (h w : ℕ) (a : Sheet) :=
  Sheet.pipe (savePair (w+w) a)
    (.pipe (keepBlock w (.pipe (advance h w) a)) (fuse h w))

def jump (h : ℕ) : ℕ → Sheet
  | 0 => leaf h
  | r+1 => combineBlocks h (size r) (jump h r)

theorem Programmed.twice {a : Sheet} (g : Programmed h r a) :
    Programmed h (r+1) (combineBlocks h (size r) a) := by
  intro t s odd e z
  have z₀ := z.trimmed (show size r ≤ size (r+1) by rw [size_next];omega)
  have z₁ := z
  rw [size_next] at z₁
  let y := (savePair (size r+size r) a).run t
  have i : Returned h (size r) y (steps s (2^r)).d (block r s) :=
    (g _ _ odd e.first z₀).cat
  have v := advance_eval (save_args z₁ a) i (block_ok odd r) e.second
  let b := Sheet.pipe (advance h (size r)) a
  have j : Returned h (size r) (b.run y) (steps (steps s (2^r)) (2^r)).d
      (block r (steps s (2^r))) := by
    rw [show b = Sheet.pipe (advance h (size r)) a by rfl,Sheet.run]
    exact g _ _ (steps_odd odd _) e.second v
  have d : |(steps (steps s (2^r)) (2^r)).d| < 2^h := by
    have u := e.second
    unfold Enough size at u
    push_cast at u
    apply (steps_d _ _).trans_lt
    push_cast;exact u
  have f := fuse_eval j.cat (keep_eval i b) (block_ok (steps_odd odd _) r)
    (block_ok odd r) d
  rw [combineBlocks,Sheet.run,Sheet.run,size_next,block,pow_succ,mul_two,steps_add]
  exact f

theorem jump_eval (h r : ℕ) : Programmed h r (jump h r) := by
  induction r with
  | zero => exact leaf_eval _
  | succ r ih => exact ih.twice

end SU8.CommonDivisor
