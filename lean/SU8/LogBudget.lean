import SU8.WordGadgets
import SU8.Prices

/-! Logarithmic control registers and their cost. Prices here depend on public sizes alone. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
def width (x : ℕ) := Nat.log 2 x+1

theorem width_pos (x : ℕ) : 1 ≤ width x := Nat.succ_pos _

theorem width_mono (h : x ≤ y) : width x ≤ width y :=
  Nat.add_le_add_right (Nat.log_mono_right h) _

theorem width_lt (x : ℕ) : x < 2^width x :=
  Nat.lt_pow_succ_log_self (by decide) _

theorem width_le (h : x < 2^n) : width x ≤ n+1 := by
  have a := width_mono h.le
  simpa only [width,Nat.log_pow (by decide : 1<2)] using a

theorem width_sum (x y : ℕ) : width (x+y) ≤ width x+width y+2 := by
  have u := width_lt x
  have v := width_lt y
  have l := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right (width x) (width y))
  have r := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left (width y) (width x))
  exact width_le (n:=width x+width y+1) (by rw [pow_succ];omega)

theorem width_product (x y : ℕ) : width (x*y) ≤ width x+width y+1 :=
  width_le (by rw [pow_add];exact Nat.mul_lt_mul'' (width_lt x) (width_lt y))

def rate (A e n : ℕ) := A * (width n)^e
def Light (f : ℕ → ℕ) := ∃ A e, ∀ n, f n ≤ rate A e n

variable {f g : ℕ → ℕ}

theorem Light.lit (x : ℕ) : Light (fun _ => x) :=
  ⟨x,0,fun _ => by simp [rate]⟩

theorem Light.digits : Light width := ⟨1,1,fun _ => by simp [rate]⟩

theorem Light.add (h : Light f) (k : Light g) : Light (fun n => f n+g n) := by
  obtain ⟨A,e,u⟩ := h
  obtain ⟨B,d,v⟩ := k
  refine ⟨A+B,e+d,fun n => (Nat.add_le_add (u n) (v n)).trans ?_⟩
  rw [rate,rate,rate,add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (width_pos n) (Nat.le_add_right _ _)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (width_pos n) (Nat.le_add_left _ _)))

theorem Light.mul (h : Light f) (k : Light g) : Light (fun n => f n*g n) := by
  obtain ⟨A,e,u⟩ := h
  obtain ⟨B,d,v⟩ := k
  refine ⟨A*B,e+d,fun n => (Nat.mul_le_mul (u n) (v n)).trans_eq ?_⟩
  unfold rate
  rw [pow_add];ac_rfl

theorem Light.quasi (h : Light f) (k : BitNetwork.Quasi g) :
    BitNetwork.Quasi (fun n => f n*g n) := by
  obtain ⟨A,e,u⟩ := h
  obtain ⟨B,d,v⟩ := k
  refine ⟨A*B,e+d,fun n hn => (Nat.mul_le_mul (u n) (v n hn)).trans_eq ?_⟩
  unfold rate width BitCost.fast
  rw [pow_add];ac_rfl

end SU8.Generator
