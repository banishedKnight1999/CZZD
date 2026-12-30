import SU8.FrameMemory

/-! A fixed number of steps suffices for every input. A disabled iteration still
incurs its full cost and preserves both data registers. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.Program
open SU8.BitNetwork (Quasi)
variable {x : Bus} {l : Limits} {P Q : Type}
def Realizes (l : Limits) (a : Layout P) (z : Sheet) (t : Program.Tree P) :=
  ∀ (r : P → ℕ) (x : Bus), Ready l a r x → val z x = t.eval l r

def start (l : Limits) (d : ℕ) (t u v : Sheet) :=
  stack (const 1 0) u v t (many d (grab l.width))

def tick (l : Limits) (d : ℕ) (f g : Sheet) (j : ℕ) :=
  let next := const l.width (j+1)
  let stop := grab l.width 3
  let on := leq l.width next stop
  stack next (mux l.width on f (grab l.width 1)) (mux l.width on g (grab l.width 2))
    stop (many d (fun i => grab l.width (i+4)))

variable {a : Layout P} {r : P → ℕ} {s : ℕ × ℕ} {c : ℕ}
variable {p q m₀ : Program.Tree P} {t u v f g : Sheet} {b d : Program.Tree (Frame P)}

theorem start_eval (h : Ready l a r x) (ht : Realizes l a t m₀)
    (hu : Realizes l a u p) (hv : Realizes l a v q) :
    Stored l a r 0 (m₀.eval l r) (p.eval l r,q.eval l r) ((start l a.slots t u v).run x) := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄⟩ := stack_eval x (const 1 0) u v t (many a.slots (grab l.width))
  refine ⟨a₀.trans (by simp),a₁.trans (hu _ _ h),a₂.trans (hv _ _ h),a₃.trans (ht _ _ h),?_⟩
  intro i
  rw [start,a₄,many_apply _ _ (a.fits i),val_grab,h i,cut_cut]

def updated (l : Limits) (r : P → ℕ) (j c : ℕ) (s : ℕ × ℕ) (b d : Program.Tree (Frame P)) :=
  if j < c then (b.eval l (frame r j s),d.eval l (frame r j s)) else s

theorem tick_eval (e : Regular l) (h : Stored l a r j c s x) (hj : j < l.count)
    (hc : c < 2^l.width) (hs : s.1 < 2^l.width ∧ s.2 < 2^l.width)
    (hf : Realizes l a.inside f b) (hg : Realizes l a.inside g d) :
    Stored l a r (j+1) c (updated l r j c s b d) ((tick l a.slots f g j).run x) := by
  let n := const l.width (j+1)
  let t := grab l.width 3
  let y := leq l.width n t
  have h₀ : val n x = j+1 := by rw [show n = const l.width (j+1) from rfl,val_const];exact cut_eq (e.counter hj)
  have h₁ : val t x = c := by simp [t,h.endAt,cut_eq hc]
  have hy : (val y x).testBit 0 = decide (j < c) := by
    rw [show y = leq l.width n t from rfl,val_leq,h₀,h₁,cut_eq (e.counter hj),cut_eq hc,bit0]
    rfl
  obtain ⟨a₀,a₁,a₂,a₃,a₄⟩ := stack_eval x n
    (mux l.width y f (grab l.width 1)) (mux l.width y g (grab l.width 2))
    t (many a.slots (fun i => grab l.width (i+4)))
  have hr := h.ready (e.counter hj.le) hs.1 hs.2
  refine ⟨a₀.trans h₀,a₁.trans ?_,a₂.trans ?_,a₃.trans h₁,?_⟩
  · rw [val_mux,hy,hf _ _ hr,val_grab,h.first,cut_eq hs.1,cut_eq hs.1,
      cut_eq (Program.Tree.fits _ _ _)]
    simp only [updated,decide_eq_true_eq];split <;> rfl
  · rw [val_mux,hy,hg _ _ hr,val_grab,h.second,cut_eq hs.2,cut_eq hs.2,
      cut_eq (Program.Tree.fits _ _ _)]
    simp only [updated,decide_eq_true_eq];split <;> rfl
  intro i
  exact (a₄ _).trans (by rw [many_apply _ _ (a.fits i),val_grab,h.copied,cut_cut])

end SU8.Board
