import SU8.SheetConvolution

/-! The balanced addition tree allocates registers in proportion to the number of
limbs beneath each node. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.BinaryTransform
variable {x : Bus} {p q : ℕ}
open SU8.BitNetwork (room room_le join_halves)

def gather (b w : ℕ) : ℕ → ℕ → Sheet
  | 0,i => grab w i
  | k+1,i =>
    let l := room w b k
    add (l+b*2^k) (gather b w k i)
      (Board.left l (b*2^k) (gather b w k (i+2^k)))

theorem gather_eval (b w k i : ℕ) (x : Bus) (f : ℕ → ℕ)
    (h : ∀ j, j < 2^k → x (i+j) = f j) (g : ∀ j, j < 2^k → f j < 2^w) :
    val (gather b w k i) x = assemble b (2^k) f ∧ assemble b (2^k) f < 2^room w b k := by
  induction k generalizing f i with
  | zero =>
    have t := h 0 (by decide)
    have e := g 0 (by decide)
    simp only [Nat.add_zero] at t
    simp [gather,assemble,t,cut_eq e]
    exact e.trans_le (Nat.pow_le_pow_right (by decide) (by unfold room;simp;omega))
  | succ k ih =>
    have u (j : ℕ) (l : j < 2^k) : j < 2^(k+1) := by rw [pow_succ];omega
    have v (j : ℕ) (l : j < 2^k) : 2^k+j < 2^(k+1) := by rw [pow_succ];omega
    obtain ⟨p,a⟩ := ih i f (fun j t => h j (u j t)) (fun j t => g j (u j t))
    obtain ⟨q,c⟩ := ih (i+2^k) (fun j => f (2^k+j))
      (fun j t => by rw [add_assoc];exact h _ (v j t)) (fun j t => g _ (v j t))
    have e := shift_lt c (b*2^k)
    have z := a.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ (b*2^k)))
    rw [join_halves]
    constructor
    · rw [gather,val_add,val_left,p,q,cut_eq z,cut_eq c,cut_eq e]
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) (room_le _ _ _))
    rw [pow_succ];omega

theorem gather_fee (b w k i : ℕ) :
    (gather b w k i).fee ≤ 2^k*(k+1)*(50*(w+b+1)) := by
  induction k generalizing i with
  | zero => simp [gather];omega
  | succ k ih =>
    have a := ih i
    have d := ih (i+2^k)
    have u : 0 < (2:ℕ)^k := by positivity
    rw [gather,fee_add,fee_left,room,pow_succ]
    nlinarith

end SU8.Board
