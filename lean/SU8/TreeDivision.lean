import SU8.TreeProduct
import SU8.IndexQuotient

/-! Long division on the pointer machine. A restored remainder reuses the suffix.
Division by zero follows the index convention. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.IndexBits
variable {s t w v : Word} {i o : Bool}

def qr (z : QR) := words z.quotient z.residue

def shifted :=
  pair (pair (pair (seq right (seq left left)) (seq left right)) (seq right right)) (seq left left)

theorem shifted_exec (s t : Word) (i : Bool) (z : QR) :
    Exec Γ shifted (.node (qr z) (words (i::s) t))
      (.node (words (i::z.residue) t) (string z.quotient)) 17 :=
  ((Exec.snd.seq Exec.fst.first).pair Exec.fst.second |>.pair Exec.snd.second).pair Exec.fst.first

def restoreQR : Cmd := branch (seq left right)
  (pair (pair nil (seq right right)) (seq (seq (seq right left) left) trim))
  (pair (pair (lit true) (seq right right)) (seq left left))

theorem restoreQR_exec (s t w : Word) (u : Word × Bool) :
    Exec Γ restoreQR (.node (result u) (.node (words s t) (string w)))
      (if u.2 then words (false::w) (store s) else words (true::w) u.1)
      (24*s.length+20) := by
  rcases u with ⟨_,_|_⟩
  · exact (Exec.fst.second.no (((Exec.lit true).pair Exec.snd.second).pair
      Exec.fst.first)).pad (by omega)
  · apply Exec.pad (m := 3+((1+3+1)+(5+(24*s.length+4)+1)+1)+1) _ (by omega)
    exact Exec.fst.second.yes ((Exec.nil.pair Exec.snd.second).pair
      (Exec.snd.first.first.seq (trim_exec s)))

def divideOne := share (seq left minus) restoreQR

theorem divideOne_exec (s t w : Word) :
    Exec Γ divideOne (.node (words s t) (string w))
      (if (subtract s t).2 then words (false::w) (store s)
        else words (true::w) (subtract s t).1)
      (6*columns s t+24*s.length+25) :=
  ((minus_exec s t).toLeft.share (restoreQR_exec s t w (subtract s t))).pad (by omega)

def divideBody := branch left (share (seq popLeft call) (seq shifted divideOne)) (pair nil nil)

def divideAll := recur divideBody

theorem divideAll_exec (s t : Word) :
    Exec Γ divideAll (words s t) (qr (divide s t)) (32*(divide s t).steps) := by
  induction s with
  | nil => exact (Exec.fst.no (Exec.nil.pair Exec.nil)).recur.pad (by simp [divide])
  | cons i s ih =>
    let z := divide s t
    have e := shifted_exec (Γ := divideBody::Γ) s t i z
    have k := divideOne_exec (Γ := divideBody::Γ) (i::z.residue) t z.quotient
    have h := ((popLeft_exec s t i).seq ih.call).share (e.seq k)
    rw [divide]
    split <;> rename_i hh <;> simp only [z,hh,if_false,if_true] at h <;>
      exact (Exec.fst.yes h).recur.pad (by dsimp only;omega)

def quotient (q : Bool) := branch right
  (seq divideAll (seq (if q then left else right) trim)) (if q then nil else left)

theorem quotient_exec (s t : Word) (i : Bool) :
    Exec Γ (quotient i) (words s t) (string (choose i s t).value) (32*(choose i s t).steps) := by
  cases t with
  | nil =>
    cases i
    · exact (Exec.snd.no Exec.fst).pad (by simp [choose])
    · exact (Exec.snd.no Exec.nil).pad (by simp [choose])
  | cons b t =>
    cases i
    · simp only [choose,List.isEmpty_cons,Bool.false_eq_true,if_false,quotient]
      exact (Exec.snd.yes ((divideAll_exec s (b::t)).seq
        (trim_exec (divide s (b::t)).residue).toRight)).pad (by omega)
    · simp only [choose,List.isEmpty_cons,Bool.false_eq_true,if_false,if_true,quotient]
      exact (Exec.snd.yes ((divideAll_exec s (b::t)).seq
        (trim_exec (divide s (b::t)).quotient).toLeft)).pad (by omega)

end SU8.RAM
