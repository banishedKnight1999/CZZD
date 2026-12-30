import SU8.FrameSequence

/-! A single recursive compiler generates finite Boolean scans from register
expressions. It has no proof or sample arguments. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.Program
open SU8.BitNetwork (Quasi)
variable {x : Bus} {l : Limits} {P Q : Type}
def lower (l : Limits) {P : Type} (a : Layout P) : Program.Tree P → Sheet
  | .lit m => const l.width m
  | .size => const l.width l.n
  | .load p => grab l.width (a.index p)
  | .bin o x y => call (primitive l.width o) (lower l a x) (lower l a y)
  | .mux c x y => choose l.width (lower l a c) (lower l a x) (lower l a y)
  | .repeat z m x y f g => cycling l a.slots z (lower l a m) (lower l a x) (lower l a y)
    (lower l a.inside f) (lower l a.inside g)

theorem Realizes.fits {z : Sheet} {a : Layout P} {t : Program.Tree P} {r : P → ℕ}
    (v : Realizes l a z t) (h : Ready l a r x) : val z x < 2^l.width :=
  (v _ _ h).trans_lt (t.fits _ _)

theorem lower_eval (e : Regular l) (a : Layout P) (t : Program.Tree P) :
    Realizes l a (lower l a t) t := by
  induction t with
  | lit | size =>
    intro r x _
    rw [lower,Program.Tree.eval,val_const];rfl
  | load p =>
    intro r x h
    rw [lower,Program.Tree.eval,val_grab,h,cut_cut];rfl
  | bin o v w ih jh =>
    intro r x h
    rw [lower,Program.Tree.eval,val_call,primitive_eval e.pos,pair_zero,pair_one,
      ih a r x h,jh a r x h]
    · rw [pair_zero];exact (ih a).fits h
    rw [pair_one];exact (jh a).fits h
  | mux c v w hc hv hw =>
    intro r x h
    rw [lower,Program.Tree.eval,choose_eval e.pos ((hc a).fits h)
      ((hv a).fits h) ((hw a).fits h),hc a r x h,hv a r x h,hw a r x h]
  | «repeat» z m x y f g hm hx hy hf hg =>
    rw [lower]
    exact cycling_eval e z (hm a) (hx a) (hy a) (hf _) (hg _)

end SU8.Board
