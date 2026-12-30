import SU8.TreeSheet

/-! Each loop pays for all iterations up to the public limit. That charge includes
reading the guard, writing both registers and retaining the enclosing frame. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.Program
open SU8.BitNetwork (Quasi)
variable {x : Bus} {l : Limits} {P Q : Type}
def relay (d w : ℕ) := d*(w+1+1)+100*(w+1)

theorem start_fee (l : Limits) (d : ℕ) (t u v : Sheet) :
    (start l d t u v).fee ≤ t.fee+u.fee+v.fee+relay d l.width := by
  have h := many_fee (n:=d) (grab l.width) (w:=l.width+1) (fun _ _ => le_rfl)
  simp only [start,stack,fee_pair,fee_const,relay];omega

theorem tick_fee (l : Limits) (d : ℕ) (f g : Sheet) (j : ℕ) :
    (tick l d f g j).fee+1 ≤ f.fee+g.fee+relay d l.width := by
  have h := many_fee (n:=d) (fun i => grab l.width (i+4))
    (w:=l.width+1) (fun _ _ => le_rfl)
  simp only [tick,stack,fee_pair,fee_leq,fee_mux,fee_const,fee_grab,relay];omega

theorem unroll_fee (l : Limits) (d : ℕ) (t u v f g : Sheet) (j : ℕ) :
    (unroll l d t u v f g j).fee ≤ t.fee+u.fee+v.fee+relay d l.width +
      j*(f.fee+g.fee+relay d l.width) := by
  induction j with
  | zero => simpa [unroll] using start_fee l d t u v
  | succ j ih =>
    have h := tick_fee l d f g j
    rw [unroll,fee_pipe,Nat.succ_mul j]
    omega

theorem cycle_fee (l : Limits) (d : ℕ) (s : Bool) (t u v f g : Sheet) :
    (cycling l d s t u v f g).fee ≤ t.fee+u.fee+v.fee+2*relay d l.width +
      l.count*(f.fee+g.fee+relay d l.width) := by
  have h := unroll_fee l d t u v f g l.count
  simp only [cycling,fee_pipe,fee_grab]
  unfold relay at *
  omega

theorem relay_quasi (k d : ℕ) :
    Quasi (fun n => relay d (k*n)) := by
  apply (Quasi.linear ((d+100)*k+2*d+100)).weaken
  intro n hn
  unfold relay
  nlinarith

theorem choose_fee (n : ℕ) (c a b : Sheet) :
    (choose n c a b).fee ≤ 2*c.fee+a.fee+b.fee+65*(n+1) := by
  have := test_fee n c
  rw [choose,fee_mux];omega

end SU8.Board
