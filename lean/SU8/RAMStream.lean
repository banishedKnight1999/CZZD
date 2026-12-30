import SU8.DataDispatch
import SU8.RawMatrix

/-! Fields begin with one zero for each payload bit and a delimiter. The call stack
pairs each zero with one bit without converting the length to a machine integer. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p₀ q₀ : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j p : ℕ}

open Cmd SU8.Generator
variable {s t : List Data} {w v : Word} {i o : Bool} {x y : ℕ}

open Board (Bus UnitOp Sheet cut)
open Serial (bits bits_length)
variable {f g : Bus} {B L N : ℕ}

open WireFormat (binary binary_length leader leader_length)
open Serial (packNat packQ qlength pack_length)
def marked (w : Word) := List.replicate w.length false ++ true::w
def tailsOf (w v : Word) := Data.node (string w.reverse)
  (.node (string (List.replicate w.length false)) (string v))

def moveBit := pair (pair (seq (seq right right) left) left)
  (pair (pair nil (seq right left)) (seq (seq right right) right))

theorem moveBit_exec (w v : Word) (i : Bool) :
    Exec Γ moveBit (tailsOf w (i::v)) (tailsOf (w++[i]) v) 19 := by
  simp only [tailsOf,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.length_append,List.length_cons,List.length_nil,List.replicate_succ]
  exact (Exec.snd.second.first.pair Exec.fst).pair
    ((Exec.nil.pair Exec.snd.first).pair Exec.snd.second.second)

def takeMarked := recur (branch left (pair nil (pair nil right)) (seq (seq right call) moveBit))

theorem takeMarked_exec (w v : Word) :
    Exec Γ takeMarked (string (marked w ++ v)) (tailsOf w v) (32*w.length+10) := by
  induction w using List.reverseRecOn generalizing v with
  | nil =>
    exact (Exec.fst.yes (Exec.nil.pair (Exec.nil.pair Exec.snd))).recur.pad (by decide)
  | append_singleton w i ih =>
    have e : marked (w++[i]) ++ v = false :: (marked w ++ i::v) := by
      simp [marked,List.replicate_succ,List.append_assoc]
    rw [e,List.length_append,List.length_cons,List.length_nil]
    exact (Exec.fst.no ((Exec.snd.seq (ih (i::v)).call).seq (moveBit_exec w v i))).recur.pad
      (by omega)

def parseNat := seq takeMarked (pair (seq left reverse) (seq right right))

theorem parseNat_exec (x : ℕ) (v : Word) :
    Exec Γ parseNat (string (packNat x ++ v))
      (.node (string (bits (width x) x)) (string v)) (50*width x+30) := by
  have u := takeMarked_exec (Γ:=Γ) (bits (width x) x) v
  rw [show marked (bits (width x) x) = packNat x by rw [marked,bits_length,packNat],bits_length] at u
  have e := reverse_exec (Γ:=Γ) (bits (width x) x).reverse
  rw [List.reverse_reverse,List.length_reverse,bits_length] at e
  exact (u.seq (e.toLeft.pair Exec.snd.second)).pad (by omega)

def sizeOfWord := recur (branch src (seq (seq right call) increment) nil)

theorem sizeOfWord_exec (w : Word) (hw : w.length ≤ B) :
    Exec Γ sizeOfWord (string w) (number w.length) (320*width B*w.length+4) := by
  induction w with
  | nil =>
    rw [List.length_nil,number_zero]
    exact (Exec.src.no Exec.nil).recur.pad (by omega)
  | cons i w ih =>
    rw [List.length_cons] at hw ⊢
    refine (Exec.src.yes ((Exec.snd.seq (ih (by omega)).call).seq (inc_exec _))).recur.pad ?_
    have := width_mono (by omega : w.length ≤ B)
    have := width_pos B
    rw [mul_add,mul_one]
    omega

end SU8.RAM
