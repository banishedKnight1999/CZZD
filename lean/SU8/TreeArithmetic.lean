import SU8.TreeColumn
import SU8.IndexProduct

/-! One pass per operand for the carry or borrow, then one pass to remove leading
zeroes. The final borrow also decides strict comparison. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.IndexBits
variable {s t w v : Word} {i o : Bool}

open SU8.BitNetwork (low high)

def plusLoop := recur (branch active (pair (rowOp low) (seq (next high) call)) (pair right nil))

theorem plusLoop_exec (s t : Word) (i : Bool) (e : max s.length t.length = n) :
    Exec Γ plusLoop (column s t i) (string (addLoop n s t i)) (80*n+24) := by
  induction n generalizing s t i with
  | zero =>
    have v (G) := active_exec (Γ := G) s t i
    simp only [e] at v
    exact ((v _).no (Exec.snd.pair Exec.nil)).recur.pad (by decide)
  | succ n ih =>
    have v (G) := active_exec (Γ := G) s t i
    simp only [e,decide_eq_true (Nat.succ_pos n)] at v
    rw [addLoop]
    exact ((v _).yes ((rowOp_exec low s t i).pair
      ((next_exec high s t i).seq (ih _ _ _ (tail_width s t e)).call))).recur.pad (by omega)

def plus := seq (pair src nil) (seq plusLoop trim)

theorem plus_exec (s t : Word) :
    Exec Γ plus (words s t) (string (add s t)) (6*columns s t) := by
  have e := plusLoop_exec (Γ := Γ) s t false rfl
  have h := trim_exec (Γ := Γ) (addLoop (max s.length t.length) s t false)
  rw [addLoop_length] at h
  exact ((Exec.src.pair Exec.nil).seq (e.seq h)).pad (by unfold columns;omega)

def result (z : Word × Bool) := Data.node (string z.1) (RAM.digit z.2)

def subHead : Cmd :=
  pair (pair (seq right (rowOp IndexBits.digit)) (seq left left)) (seq left right)

def minusLoop := recur (branch active (share (seq (next borrow) call) subHead) (pair nil right))

theorem minusLoop_exec (s t : Word) (i : Bool) (e : max s.length t.length = n) :
    Exec Γ minusLoop (column s t i) (result (subLoop n s t i)) (96*n+24) := by
  induction n generalizing s t i with
  | zero =>
    have v (G) := active_exec (Γ := G) s t i
    simp only [e] at v
    exact ((v _).no (Exec.nil.pair Exec.snd)).recur.pad (by decide)
  | succ n ih =>
    have v (G) := active_exec (Γ := G) s t i
    simp only [e,decide_eq_true (Nat.succ_pos n)] at v
    rw [subLoop]
    exact ((v _).yes (((next_exec borrow s t i).seq (ih _ _ _ (tail_width s t e)).call).share
      (((rowOp_exec IndexBits.digit s t i).toRight.pair Exec.fst.first).pair
        Exec.fst.second))).recur.pad (by omega)

def retain := pair (branch right nil (seq left trim)) right

theorem retain_exec (z : Word × Bool) :
    Exec Γ retain (result z) (result (if z.2 then [] else store z.1,z.2)) (24*z.1.length+12) := by
  rcases z with ⟨a,_|_⟩
  · exact ((Exec.snd.no (trim_exec a).toLeft).pair Exec.snd).pad (by dsimp;omega)
  · exact ((Exec.snd.yes Exec.nil).pair Exec.snd).pad (by dsimp;omega)

def minus := seq (pair src nil) (seq minusLoop retain)

theorem minus_exec (s t : Word) :
    Exec Γ minus (words s t) (result (subtract s t)) (6*columns s t) := by
  have e := minusLoop_exec (Γ := Γ) s t false rfl
  have h := retain_exec (Γ := Γ) (subLoop (max s.length t.length) s t false)
  rw [subLoop_length] at h
  exact ((Exec.src.pair Exec.nil).seq (e.seq h)).pad (by unfold columns;omega)

end SU8.RAM
