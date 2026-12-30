import SU8.VectorSlice

/-! Join two vector outputs without retraversing the right operand. Clipping bounds
every copied address even when the supplied offset is very large. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.Generator
variable {s t : List Data} {w v : Word} {i o : Bool} {x y : ℕ}

variable {B : ℕ}

def clip := pair left (pair (seq right minimum) (seq right right))

theorem clip_exec (s : List Data) (n j : ℕ) :
    Exec Γ clip (rangeArgs s n j) (rangeArgs s n (min j s.length))
      (200*(width j+width s.length+1)+8) :=
  (Exec.fst.pair ((minimum_exec s j).toRight.pair Exec.snd.second)).pad (by omega)

def slice := seq clip copyRange

theorem slice_exec (s : List Data) (j : ℕ) (hs : s.length ≤ B) (hn : n ≤ B) :
    Exec Γ slice (rangeArgs s n j) (linear (span s n j))
      (18000*width B*(n+1)+200*width j) := by
  have e := copyRange_exec (Γ:=Γ) s (hs.trans (Nat.le_add_right _ B))
    (Nat.add_le_add (min_le_right j s.length |>.trans hs) hn)
  have eq : span s n (min j s.length) = span s n j := by
    rcases le_total j s.length with l|l
    · rw [min_eq_left l]
    rw [min_eq_right l]
    exact span_eq _ _ _ _ le_rfl l
  rw [eq] at e
  have := width_mono hs
  have := width_pos B
  have := width_sum B B
  have := Nat.mul_le_mul_right n (show 4096*width (B+B) ≤ 18000*width B by omega)
  exact ((clip_exec s n j).seq e).pad (by rw [Nat.mul_succ _ n];omega)

def extendVector := recur (branch left
  (seq (pair (seq left left) (seq (pair (seq left right) right) call)) prepend) right)

theorem extendVector_exec (s t : List Data) (h : s.length+t.length ≤ B) :
    Exec Γ extendVector (.node (linear s) (vector t)) (vector (s++t)) (512*width B*s.length+4) := by
  induction s with
  | nil => exact (Exec.fst.no Exec.snd).recur.pad (by simp)
  | cons a s ih =>
    rw [List.length_cons] at h
    have := width_mono (show (s++t).length ≤ B by rw [List.length_append];omega)
    have := width_pos B
    rw [List.length_cons,Nat.mul_succ _ s.length]
    exact (Exec.fst.yes ((Exec.fst.first.pair
      ((Exec.fst.second.pair Exec.snd).seq (ih (by omega)).call)).seq
      (prepend_exec (s++t) a))).recur.pad (by omega)

def mergeRows := seq
  (pair (seq (pair left (pair nil (seq right left))) copyRange) (seq right right)) extendVector

theorem mergeRows_exec (s t : List Data) (hs : s.length ≤ B) (hn : n+t.length ≤ B) :
    Exec Γ mergeRows (.node (number n) (.node (vector s) (vector t)))
      (vector (span s n 0 ++ t)) (5000*width B*(n+1)) := by
  have e := copyRange_exec (Γ:=Γ) s hs (show 0+n ≤ B by omega)
  rw [rangeArgs,number_zero] at e
  have d := extendVector_exec (Γ:=Γ) (B:=B) (span s n 0) t (by rw [span_length];exact hn)
  rw [span_length] at d
  have := width_pos B
  exact ((((Exec.fst.pair (Exec.nil.pair Exec.snd.first)).seq e).pair
    Exec.snd.second).seq d).pad (by rw [Nat.mul_succ _ n];simp only [mul_assoc];omega)

end SU8.RAM
