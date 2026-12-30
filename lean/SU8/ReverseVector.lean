import SU8.TreeExpressions
import SU8.TrieInsert

/-! Flat rows of bits and vectors of rows share a representation. Keys count from
the last element so a prepend preserves all old keys. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.Generator
variable {s t : List Data} {w v : Word} {i o : Bool} {x y : ℕ}

def trie : List Data → Data
  | [] => .nil
  | a::s => write (trie s) s.length a

def vector (s : List Data) :=
  if s.isEmpty then Data.nil else .node (number s.length) (trie s)

def slot (s : List Data) (j : ℕ) := s[j]?.getD Data.nil

theorem vector_nil : vector [] = .nil := rfl

theorem vector_cons (a : Data) (s : List Data) :
    vector (a::s) = .node (number (s.length+1)) (write (trie s) s.length a) := rfl

theorem vector_len (s : List Data) : (vector s).left = number s.length := by
  cases s with
  | nil => exact number_zero.symm
  | cons => rfl

theorem vector_root (s : List Data) : (vector s).right = trie s := by cases s <;> rfl

theorem len_exec (s : List Data) : Exec Γ left (vector s) (number s.length) 1 :=
  vector_len s ▸ (Exec.left (Γ := Γ) (a := vector s))

theorem root_exec (s : List Data) : Exec Γ right (vector s) (trie s) 1 :=
  vector_root s ▸ (Exec.right (Γ := Γ) (a := vector s))

theorem slot_hit (s : List Data) (h : j < s.length) :
    lookup (trie s) (s.length-(j+1)) = slot s j := by
  induction s generalizing j with
  | nil => simp at h
  | cons a s ih =>
    rw [trie,lookup_write,List.length_cons]
    rw [List.length_cons] at h
    cases j with
    | zero =>
      rw [if_pos (by omega)]
      rfl
    | succ j =>
      rw [if_neg (by omega),Nat.succ_sub_succ,ih (by omega)]
      rfl

theorem slot_miss (s : List Data) (h : s.length ≤ j) : slot s j = .nil := by
  rw [slot,List.getElem?_eq_none h];rfl

def increment := seq (pair src (literal [true])) plus

theorem inc_exec (n : ℕ) :
    Exec Γ increment (number n) (number (n+1)) (144*width n+160) := by
  have e := add_num (Γ:=Γ) n 1
  rw [numbers,number_one] at e
  exact ((Exec.src.pair (literal_exec [true])).seq e).pad
    (by have := width_pos n;rw [show width 1 = 1 by simp [width]];simp only [List.length_cons,
      List.length_nil];omega)

def decrement := seq (pair src (literal [true])) (seq minus left)

theorem dec_exec (n : ℕ) :
    Exec Γ decrement (number n) (number (n-1)) (144*width n+160) := by
  have e := sub_num (Γ:=Γ) n 1
  rw [numbers,number_one] at e
  exact ((Exec.src.pair (literal_exec [true])).seq e.first).pad
    (by have := width_pos n;rw [show width 1 = 1 by simp [width]];simp only [List.length_cons,
      List.length_nil];omega)

def prepend := pair (seq (seq right left) increment)
  (seq (pair (pair (seq right left) (seq right right)) left) insertNode)

theorem prepend_exec (s : List Data) (a : Data) :
    Exec Γ prepend (.node a (vector s)) (vector (a::s)) (240*width s.length+200) := by
  rw [vector_cons]
  have l := (len_exec (Γ := Γ) s).toRight (c := a)
  have r := (root_exec (Γ := Γ) s).toRight (c := a)
  exact ((l.seq (inc_exec _)).pair (((l.pair r).pair Exec.fst).seq
    (write_exec _ _ _))).pad (by omega)

end SU8.RAM
