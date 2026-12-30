import SU8.VectorRead

/-! A bounded copy walks its output positions. A large unused offset is clipped in
one subtraction before the walk. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.Generator
variable {s t : List Data} {w v : Word} {i o : Bool} {x y : ℕ}

def linear (s : List Data) := s.foldr Data.node .nil

def span (s : List Data) : ℕ → ℕ → List Data
  | 0,_ => []
  | n+1,j => slot s j :: span s n (j+1)

theorem span_length (s : List Data) (n j : ℕ) : (span s n j).length = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [span,List.length_cons,ih]

theorem span_get (s : List Data) (j : ℕ) (h : k < n) :
    slot (span s n j) k = slot s (j+k) := by
  induction n generalizing j k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change slot (span s n (j+1)) k = _
      rw [ih _ (by omega)]
      congr 1
      omega

theorem span_eq (s : List Data) (n j i : ℕ) (h : s.length ≤ j) (e : s.length ≤ i) :
    span s n j = span s n i := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [span,span,slot_miss s h,slot_miss s e,ih (j+1) (i+1) (by omega) (by omega)]

def rangeArgs (s : List Data) (n j : ℕ) := Data.node (number n) (.node (number j) (vector s))

def advanceRange := pair (seq left decrement)
  (pair (seq (seq right left) increment) (seq right right))

theorem advanceRange_exec (s : List Data) (n j : ℕ) :
    Exec Γ advanceRange (rangeArgs s n j) (rangeArgs s (n-1) (j+1))
      (144*(width n+width j)+340) :=
  ((dec_exec n).toLeft.pair ((Exec.snd.first.seq (inc_exec j)).pair
    Exec.snd.second)).pad (by omega)

def copyRange := recur (branch left (pair (seq right readSlot) (seq advanceRange call)) nil)

variable {B : ℕ}

theorem copyRange_exec (s : List Data) (hb : s.length ≤ B) (hn : j+n ≤ B) :
    Exec Γ copyRange (rangeArgs s n j) (linear (span s n j)) (4096*width B*n+4) := by
  induction n generalizing j with
  | zero =>
    unfold rangeArgs
    rw [number_zero]
    exact (Exec.fst.no Exec.nil).recur.pad (by simp)
  | succ n ih =>
    obtain ⟨a,b,he⟩ := number_pos (Nat.succ_ne_zero n)
    have e (G) : Exec G left (rangeArgs s (n+1) j) (.node a b) 1 := he ▸ Exec.fst
    have sh (G) := advanceRange_exec (Γ:=G) s (n+1) j
    simp only [Nat.add_sub_cancel] at sh
    have := width_mono (show n+1 ≤ B by omega)
    have := width_mono (show j ≤ B by omega)
    have := width_mono hb
    have := width_pos B
    rw [Nat.mul_succ _ n]
    exact ((e _).yes ((readSlot_exec s j).toRight.pair
      ((sh _).seq (ih (j:=j+1) (by omega)).call))).recur.pad (by omega)

def minimum := share (seq (pair (seq right left) left) minus)
  (branch (seq left right) (seq (seq right right) left) (seq right left))

theorem minimum_exec (s : List Data) (j : ℕ) :
    Exec Γ minimum (.node (number j) (vector s)) (number (min j s.length))
      (200*(width j+width s.length+1)) := by
  have e := (((len_exec (Γ:=Γ) s).toRight).pair Exec.fst).seq (sub_num s.length j)
  by_cases h : s.length < j
  · rw [decide_eq_true h] at e
    rw [min_eq_right h.le]
    exact (e.share (Exec.fst.second.yes (Exec.snd.second.seq (len_exec s)))).pad (by omega)
  · rw [decide_eq_false h] at e
    rw [min_eq_left (le_of_not_gt h)]
    exact (e.share (Exec.fst.second.no Exec.snd.first)).pad (by omega)

end SU8.RAM
