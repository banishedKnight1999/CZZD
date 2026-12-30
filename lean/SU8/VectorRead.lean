import SU8.ReverseVector

/-! Indirect loads account for address subtraction and the trie walk. An address
past the end reads the null pointer. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.Generator
variable {s t : List Data} {w v : Word} {i o : Bool} {x y : ℕ}

def reversedKey := seq (pair (seq right left) (seq left increment)) minus

theorem reverse_exec_key (s : List Data) (n : ℕ) :
    Exec Γ reversedKey (.node (number n) (vector s))
      (.node (number (s.length-(n+1))) (digit (decide (s.length<n+1))))
      (300*(width n+width s.length+4)) := by
  have h := width_sum n 1
  rw [show width 1 = 1 by simp [width]] at h
  exact (((len_exec s).toRight.pair (inc_exec n).toLeft).seq
    (sub_num _ _)).pad (by omega)

def readSlot := share reversedKey (branch (seq left right) nil
  (seq (pair (seq left left) (seq (seq right right) right)) search))

theorem readSlot_exec (s : List Data) (n : ℕ) :
    Exec Γ readSlot (.node (number n) (vector s)) (slot s n) (400*(width n+width s.length+4)) := by
  have h := reverse_exec_key (Γ:=Γ) s n
  by_cases hn : n < s.length
  · rw [decide_eq_false (show ¬s.length < n+1 by omega)] at h
    have d := lookup_exec (Γ:=Γ) (trie s) (s.length-(n+1))
    rw [slot_hit s hn] at d
    have := width_mono (Nat.sub_le s.length (n+1))
    exact (h.share (Exec.fst.second.no ((Exec.fst.first.pair
      (Exec.snd.second.seq (root_exec s))).seq d))).pad (by omega)
  · rw [decide_eq_true (show s.length < n+1 by omega)] at h
    rw [slot_miss s (le_of_not_gt hn)]
    exact (h.share (Exec.fst.second.yes Exec.nil)).pad (by omega)

def beginVector := recur (branch src (seq (pair left (seq right call)) prepend) nil)

theorem build_exec (s : List Data) :
    Exec Γ beginVector (s.foldr Data.node .nil) (vector s)
      (512*(width s.length+1)*s.length+4) := by
  induction s with
  | nil => exact (Exec.src.no Exec.nil).recur.pad (by simp)
  | cons a s ih =>
    have d := Nat.mul_le_mul_right s.length (Nat.mul_le_mul_left 512
      (Nat.add_le_add_right (width_mono (Nat.le_add_right s.length 1)) 1))
    rw [List.length_cons,List.foldr_cons,Nat.mul_succ _ s.length]
    exact (Exec.src.yes ((Exec.fst.pair (Exec.snd.seq ih.call)).seq
      (prepend_exec s a))).recur.pad (by have := width_mono (Nat.le_add_right s.length 1);omega)

end SU8.RAM
