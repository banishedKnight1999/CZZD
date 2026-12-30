import SU8.TreeArithmetic
import SU8.IndexPower
import SU8.IndexLog

/-! Schoolbook multiplication, doubling and counting on the pointer machine. Each
recursive result is reused by address. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.IndexBits
variable {s t w v : Word} {i o : Bool}

def popLeft : Cmd := pair (seq left right) right

theorem popLeft_exec (s t : Word) (i : Bool) :
    Exec Γ popLeft (words (i::s) t) (words s t) 5 :=
  Exec.fst.second.pair .snd

def selectTail := branch (seq left left) right nil

theorem selectTail_exec (s t : Word) (i : Bool) :
    Exec Γ selectTail (words (i::s) t) (string (if i then t else [])) 5 := by
  cases i
  · exact Exec.fst.first.no Exec.nil
  · exact Exec.fst.first.yes Exec.snd

def multiply : Cmd :=
  recur (branch left (seq (pair (pair nil (seq popLeft call)) selectTail) plus) nil)

theorem multiply_exec (s t : Word) :
    Exec Γ multiply (words s t) (string (product s t).value) (32*(product s t).steps) := by
  induction s with
  | nil => exact (Exec.fst.no Exec.nil).recur.pad (by simp [product])
  | cons i s ih =>
    simp only [product]
    exact (Exec.fst.yes (((Exec.nil.pair ((popLeft_exec s t i).seq ih.call)).pair
      (selectTail_exec s t i)).seq (plus_exec (false::(product s t).value)
        (if i then t else [])))).recur.pad (by omega)

def double := seq (pair src src) append

theorem double_exec (s : Word) :
    Exec Γ double (string s) (string (s++s)) (16*s.length+8) :=
  ((Exec.src.pair .src).seq (append_exec s s)).pad (by omega)

def pushIf := branch left (pair nil right) right

theorem pushIf_exec (s : Word) (i : Bool) :
    Exec Γ pushIf (.node (RAM.digit i) (string s)) (string (if i then false::s else s)) 5 := by
  cases i
  · exact (Exec.fst.no Exec.snd).pad (by decide)
  · exact Exec.fst.yes (Exec.nil.pair Exec.snd)

def zeroLoop := recur (branch src (seq (pair left (seq (seq right call) double)) pushIf) nil)

theorem zeroLoop_exec (s : Word) :
    Exec Γ zeroLoop (string s) (string (zeros s).value) (32*(zeros s).steps) := by
  induction s with
  | nil => exact (Exec.src.no Exec.nil).recur.pad (by decide)
  | cons i s ih =>
    simp only [zeros]
    exact (Exec.src.yes ((Exec.fst.pair ((Exec.snd.seq ih.call).seq
      (double_exec _))).seq (pushIf_exec _ _))).recur.pad (by omega)

def twoPower := seq (pair zeroLoop (literal [true])) append

theorem twoPower_exec (s : Word) :
    Exec Γ twoPower (string s) (string (exponent s).value) (32*(exponent s).steps) := by
  simp only [exponent]
  exact (((zeroLoop_exec s).pair (literal_exec [true])).seq
    (append_exec _ _)).pad (by simp only [List.length_cons,List.length_nil];omega)

def countBits := recur (branch src (seq (pair (seq right call) (literal [true])) plus) nil)

theorem countBits_exec (s : Word) :
    Exec Γ countBits (string s) (string (count s).value) (32*(count s).steps) := by
  induction s with
  | nil => exact (Exec.src.no Exec.nil).recur.pad (by decide)
  | cons i s ih =>
    simp only [count]
    exact (Exec.src.yes (((Exec.snd.seq ih.call).pair (literal_exec [true])).seq
      (plus_exec _ _))).recur.pad (by simp only [List.length_cons,List.length_nil];omega)

end SU8.RAM
