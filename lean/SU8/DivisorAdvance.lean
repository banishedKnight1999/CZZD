import SU8.DivisorLeaf

/-! Apply the first block to the full input window. The division by 4^m is exact,
hence the next m updates see the correct low bits. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
variable {i j h w : ℕ} {t : Bus} {s : State} {M N : Block}
def savePair (n : ℕ) (a : Sheet) :=
  Sheet.cat 5 a (pair (grab n 1) (grab n 2))

structure Arguments (t : Bus) (s : State) (n : ℕ) : Prop where
  lhs : t 5 = bits n s.x
  rhs : t 6 = bits n s.y

theorem Returned.cat {a b : Sheet} (v : Returned h w (a.run t) d M) :
    Returned h w ((Sheet.cat 5 a b).run t) d M :=
  ⟨(cat_first (by decide)).trans v.count,(cat_first (by decide)).trans v.a,
    (cat_first (by decide)).trans v.b,(cat_first (by decide)).trans v.c,
    (cat_first (by decide)).trans v.d₁⟩

theorem save_args (e : Entry h n t s) (a : Sheet) :
    Arguments ((savePair n a).run t) s n := by
  unfold savePair
  constructor
  · rw [cat_second (k:=5) (j:=0),pair_zero,val_grab];exact e.lhs
  · rw [cat_second (k:=5) (j:=1),pair_one,val_grab];exact e.rhs

def applyRow (w i : ℕ) : Sheet :=
  let n := w+w
  right w w (dot n (widen (w+1) n i) (widen (w+1) n (i+1)) (grab n 5) (grab n 6))

theorem applyRow_eval {a b : ℤ} (v : Arguments t s (w+w)) (hw : 2 ≤ w)
    (p : t i = bits (w+2) a) (q : t (i+1) = bits (w+2) b)
    (l : |a| < 2^(w+1)) (g : |b| < 2^(w+1)) (u : a*s.x+b*s.y = 2^w*z) :
    val (applyRow w i) t = bits w z := by
  have e : w+1+1 ≤ w+w := by omega
  have x : val (grab (w+w) 5) t = bits (w+w) s.x := by
    rw [val_grab,v.lhs,cut_eq (bits_lt _ _)]
  have y : val (grab (w+w) 6) t = bits (w+w) s.y := by
    rw [val_grab,v.rhs,cut_eq (bits_lt _ _)]
  rw [applyRow,val_right,dot_eval (widen_eval p l e) (widen_eval q g e) x y,u,
    bits_drop le_rfl]

def advance (h w : ℕ) : Sheet := triple (grab (h+1) 0) (applyRow w 1) (applyRow w 3)

theorem advance_eval (a : Arguments t s (size r+size r))
    (b : Returned h (size r) t (steps s (2^r)).d M) (u : Describes M s (2^r))
    (q : Enough h (size r) (steps s (2^r))) :
    Entry h (size r) ((advance h (size r)).run t) (steps s (2^r)) := by
  have e := size_gt r
  obtain ⟨a₀,a₁,b₀,b₁⟩ := u.limits
  have x := u.fst
  have y := u.snd
  rw [denom,Block.topValue] at x
  rw [denom,Block.bottomValue] at y
  obtain ⟨g,l,m⟩ := three_out t (grab (h+1) 0) (applyRow (size r) 1) (applyRow (size r) 3)
  unfold advance
  constructor
  · rw [g,val_grab,b.count,cut_eq (bias_spec q.clock).2]
  · rw [l,applyRow_eval a e b.a b.b a₀ a₁ x,cut_eq (bits_lt _ _)]
  · rw [m,applyRow_eval a e b.c b.d₁ b₀ b₁ y,cut_eq (bits_lt _ _)]

end SU8.CommonDivisor
