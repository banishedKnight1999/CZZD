import SU8.DivisorAdvance

/-! Save the first transition matrix across the second call, then multiply in execution order. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
variable {i j h w : ℕ} {t : Bus} {s : State} {M N : Block}
def keepBlock (w : ℕ) (a : Sheet) :=
  Sheet.cat 5 a (many 4 (fun j => grab (w+2) (j+1)))

structure Kept (t : Bus) (w : ℕ) (M : Block) : Prop where
  a : t 5 = bits (w+2) M.a
  b : t 6 = bits (w+2) M.b
  c : t 7 = bits (w+2) M.c
  d : t 8 = bits (w+2) M.d

theorem keep_eval (g : Returned h w t d M) (a : Sheet) :
    Kept ((keepBlock w a).run t) w M := by
  have b (i : ℕ) (e : i < 4) :
      (keepBlock w a).run t (5+i) = cut (w+2) (t (i+1)) := by
    rw [keepBlock,cat_second,many_apply _ _ e,val_grab]
  refine ⟨(b 0 (by decide)).trans ?_,(b 1 (by decide)).trans ?_,
    (b 2 (by decide)).trans ?_,(b 3 (by decide)).trans ?_⟩
  · rw [g.a,cut_eq (bits_lt _ _)]
  · rw [g.b,cut_eq (bits_lt _ _)]
  · rw [g.c,cut_eq (bits_lt _ _)]
  · rw [g.d₁,cut_eq (bits_lt _ _)]

def mixed (w i j : ℕ) :=
  let a := widen (w+1) (w+w+2)
  dot (w+w+2) (a i) (a (i+1)) (a j) (a (j+2))

theorem mixed_eval {a b c d : ℤ}
    (u : t i = bits (w+2) a) (v : t (i+1) = bits (w+2) b)
    (p : t j = bits (w+2) c) (q : t (j+2) = bits (w+2) d)
    (g : |a| < 2^(w+1)) (l : |b| < 2^(w+1))
    (k : |c| < 2^(w+1)) (m : |d| < 2^(w+1)) :
    val (mixed w i j) t = bits (w+w+2) (a*c+b*d) := by
  have e : w+1+1 ≤ w+w+2 := by omega
  exact dot_eval (widen_eval u g e) (widen_eval v l e) (widen_eval p k e) (widen_eval q m e)

def fuse (h w : ℕ) :=
  five (grab (h+1) 0) (mixed w 1 5) (mixed w 1 6) (mixed w 3 5) (mixed w 3 6)

theorem fuse_eval {s' : State} (a : Returned h (size r) t d M) (b : Kept t (size r) N)
    (hm : Describes M s (2^r)) (hn : Describes N s' (2^r)) (e : |d| < 2^h) :
    Returned h (size r+size r) ((fuse h (size r)).run t) d (join M N) := by
  obtain ⟨i,j,k,l⟩ := hm.limits
  obtain ⟨m,n,p,q⟩ := hn.limits
  obtain ⟨z,u,v,x,y⟩ := five_out t (grab (h+1) 0) (mixed (size r) 1 5) (mixed (size r) 1 6)
    (mixed (size r) 3 5) (mixed (size r) 3 6)
  exact ⟨z.trans (by rw [val_grab,a.count,cut_eq (bias_spec e).2]),
    u.trans (mixed_eval a.a a.b b.a b.c i j m p),v.trans (mixed_eval a.a a.b b.b b.d i j n q),
    x.trans (mixed_eval a.c a.d₁ b.a b.c k l m p),y.trans (mixed_eval a.c a.d₁ b.b b.d k l n q)⟩

end SU8.CommonDivisor
