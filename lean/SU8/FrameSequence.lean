import SU8.FrameTransition

/-! A prefix of j physical iterations holds exactly the first min(j,c) logical
updates. The same statement applies to every nesting depth. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.Program
open SU8.BitNetwork (Quasi)
variable {x : Bus} {l : Limits} {P Q : Type}
def unroll (l : Limits) (d : ℕ) (t u v f g : Sheet) : ℕ → Sheet
  | 0 => start l d t u v
  | j+1 => .pipe (unroll l d t u v f g j) (tick l d f g j)

def cycling (l : Limits) (d : ℕ) (b : Bool) (t u v f g : Sheet) :=
  Sheet.pipe (unroll l d t u v f g l.count) (grab l.width (if b then 2 else 1))

variable {a : Layout P} {r : P → ℕ}
variable {p q m₀ : Program.Tree P} {t u v f g : Sheet} {b d : Program.Tree (Frame P)}

def sequenceAt (l : Limits) (r : P → ℕ) (p q : Program.Tree P)
    (b d : Program.Tree (Frame P)) (j : ℕ) :=
  steps (fun i s => b.eval l (frame r i s)) (fun i s => d.eval l (frame r i s))
    (p.eval l r,q.eval l r) j

theorem sequence_fits (l : Limits) (r : P → ℕ) (p q : Program.Tree P)
    (b d : Program.Tree (Frame P)) (j : ℕ) :
    (sequenceAt l r p q b d j).1 < 2^l.width ∧ (sequenceAt l r p q b d j).2 < 2^l.width := by
  cases j with
  | zero => exact ⟨p.fits l r,q.fits l r⟩
  | succ j => exact ⟨b.fits _ _,d.fits _ _⟩

theorem logical_step (l : Limits) (r : P → ℕ) (p q : Program.Tree P)
    (b d : Program.Tree (Frame P)) (j c : ℕ) :
    updated l r j c (sequenceAt l r p q b d (min c j)) b d =
      sequenceAt l r p q b d (min c (j+1)) := by
  unfold updated
  split
  next h =>
    rw [min_eq_right h.le,min_eq_right h];rfl
  next h =>
    rw [min_eq_left (le_of_not_gt h),min_eq_left (by omega)]

theorem unroll_eval (e : Regular l) (h : Ready l a r x)
    (ht : Realizes l a t m₀) (hu : Realizes l a u p) (hv : Realizes l a v q)
    (hf : Realizes l a.inside f b) (hg : Realizes l a.inside g d) (hj : j ≤ l.count) :
    Stored l a r j (m₀.eval l r) (sequenceAt l r p q b d (min (m₀.eval l r) j))
      ((unroll l a.slots t u v f g j).run x) := by
  induction j with
  | zero =>
    rw [unroll,min_eq_right (Nat.zero_le _)]
    exact start_eval h ht hu hv
  | succ j ih =>
    rw [unroll,Sheet.run,← logical_step]
    exact tick_eval e (ih (by omega)) hj (m₀.fits l r) (sequence_fits _ _ _ _ _ _ _) hf hg

theorem cycling_eval (e : Regular l) (z : Bool)
    (ht : Realizes l a t m₀) (hu : Realizes l a u p) (hv : Realizes l a v q)
    (hf : Realizes l a.inside f b) (hg : Realizes l a.inside g d) :
    Realizes l a (cycling l a.slots z t u v f g) (.repeat z m₀ p q b d) := by
  intro r x h
  have u := unroll_eval e h ht hu hv hf hg le_rfl
  have w := sequence_fits l r p q b d (min (m₀.eval l r) l.count)
  rw [cycling,val_pipe,val_grab,Program.Tree.eval]
  cases z
  · exact (congrArg (cut l.width) u.first).trans (cut_eq w.1)
  exact (congrArg (cut l.width) u.second).trans (cut_eq w.2)

end SU8.Board
