import SU8.TreeCombinators

/-! Copy, reverse and normalize little-endian bit strings. Normalization computes
the shortened suffix just once. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.IndexBits
variable {s t w v : Word} {i o : Bool}

def append : Cmd :=
  recur (branch left (pair (seq left left) (seq (pair (seq left right) right) call)) right)

theorem append_exec (s t : Word) :
    Exec Γ append (.node (string s) (string t)) (string (s++t)) (16*s.length+4) := by
  induction s with
  | nil => exact (Exec.fst.no Exec.snd).recur
  | cons i s ih =>
    rw [List.length_cons]
    exact (Exec.fst.yes (Exec.fst.first.pair
      ((Exec.fst.second.pair Exec.snd).seq ih.call))).recur.pad (by omega)

def flip : Cmd :=
  recur (branch left (seq (pair (seq left right) (pair (seq left left) right)) call) right)

theorem flip_exec (s t : Word) :
    Exec Γ flip (.node (string s) (string t)) (string (s.reverse++t)) (16*s.length+4) := by
  induction s generalizing t with
  | nil => exact (Exec.fst.no Exec.snd).recur
  | cons i s ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc]
    exact (Exec.fst.yes ((Exec.fst.second.pair
      (Exec.fst.first.pair Exec.snd)).seq (ih (i::t)).call)).recur.pad (by omega)

def reverse : Cmd := seq (pair src nil) flip

theorem reverse_exec (s : Word) :
    Exec Γ reverse (string s) (string s.reverse) (16*s.length+8) := by
  have k := flip_exec (Γ := Γ) s []
  rw [List.append_nil] at k
  exact (Exec.src.pair .nil).seq k |>.pad (by omega)

def includeBit := pair (seq right left) left

def trimmed := branch (seq right left) includeBit (branch left includeBit nil)

theorem trimmed_exec (i : Bool) (s t : Word) :
    Exec Γ trimmed (.node (string t) (string (i::s)))
      (string (if !i && t.isEmpty then [] else i::t)) 12 := by
  have v : Exec Γ includeBit (.node (string t) (string (i::s)))
      (string (i::t)) 5 := Exec.snd.first.pair .fst
  cases i with
  | true => exact (Exec.snd.first.yes v).pad (by decide)
  | false =>
    cases t with
    | nil => exact (Exec.snd.first.no (Exec.fst.no .nil)).pad (by decide)
    | cons b t => exact (Exec.snd.first.no (Exec.fst.yes v)).pad (by decide)

def trim : Cmd := recur (branch src (share (seq right call) trimmed) nil)

theorem trim_exec (s : Word) :
    Exec Γ trim (string s) (string (store s)) (24*s.length+4) := by
  induction s with
  | nil => exact (Exec.src.no Exec.nil).recur
  | cons i s ih =>
    rw [List.length_cons,store]
    exact (Exec.src.yes ((Exec.snd.seq ih.call).share
      (trimmed_exec i s (store s)))).recur.pad (by omega)

end SU8.RAM
