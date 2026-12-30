import SU8.WidthStage
import SU8.IntervalSearch

/-! Both binary searches in Newton initialization can run for
a fixed number of iterations even on an invalid interval. -/
open SU8.Newton
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

def move (f : ℕ → Bool) (u : ℕ × ℕ) :=
  let m := (u.1+u.2)/2
  (if f m then m else u.1, if f m then u.2 else m)

theorem advance_search (f : ℕ → Bool) (k a b : ℕ) :
    search f (k+1) a b = move f (search f k a b) := by
  induction k generalizing a b with
  | zero =>
    simp only [search,move]
    split <;> rfl
  | succ k ih =>
    conv => lhs;rw [search]
    conv => rhs;rw [search]
    split <;> apply ih

def pairRegs (a b : Val S ℕ) : Banks S := fun i => register (a i) ∪ register (b i)

theorem N.pair (h : N S a) (g : N S b) : Can S (pairRegs (S:=S) a b) :=
  h.build.both g.build

theorem N.smaller (h : N S b) (e : ∀ i x, a i x ≤ b i x) (g : Can S (data (S:=S) a))
    (u : FitsLinear S a → Uniform S a) :
    N S a := by
  obtain ⟨C,hC,w⟩ := h.width
  have q : FitsLinear S a := ⟨C,hC,fun i x => (e i x).trans_lt (w i x)⟩
  exact ⟨q,g,u q⟩

theorem left (h : Can S (pairRegs (S:=S) a b)) : Can S (data (S:=S) a) :=
  h.provides fun _ => (join.mp (Feeds.refl _)).1

theorem right (h : Can S (pairRegs (S:=S) a b)) : Can S (data (S:=S) b) :=
  h.provides fun _ => (join.mp (Feeds.refl _)).2

theorem binary_search (h : N S b) {k : S.Shape → ℕ} (e : Short S k)
    {f : Val S (ℕ → Bool)}
    (test : ∀ (r : State S) (u : Val (loop S k r) ℕ), N (loop S k r) u →
      (∀ i x, u i x ≤ b i.1 x) → B (loop S k r) (fun i x => f i.1 x (u i x))) :
    N S (fun i x => (search (f i x) (k i) 0 (b i x)).2) := by
  let v (i : S.Shape) (j : ℕ) (x : S.In i) := search (f i x) j 0 (b i x)
  let r : State S := ⟨fun i j =>
    register (fun x => (v i j x).1) ∪ register (fun x => (v i j x).2),v⟩
  have w (i : S.Shape) (j : ℕ) (x : S.In i) : (v i j x).1 ≤ (v i j x).2 ∧
      (v i j x).2 ≤ b i x := by
    have q := Newton.width (f i x) j 0 (b i x) (by omega)
    exact ⟨q.2.1,q.2.2.1⟩
  have g : Can S (fun i => r i (k i)) ∧ PairProgram S (fun i => v i (k i)) := by
    apply execute_loop (r:=r) e
    · exact ⟨(N.const S 0).pair h,Uniform.lit S 0,h.program⟩
    let l : Val (loop S k r) ℕ := fun i x => (v i.1 i.2 x).1
    let y : Val (loop S k r) ℕ := fun i x => (v i.1 i.2 x).2
    have z : Can (loop S k r) (pairRegs (S:=loop S k r) l y) := current S k r
    have hl : N (loop S k r) l := (h.lift k r).smaller
      (fun i x => (w i.1 i.2 x).1.trans (w i.1 i.2 x).2) (left z)
      (fun w => Uniform.reader Program.Frame.first w (fun _ _ => rfl))
    have hy : N (loop S k r) y := (h.lift k r).smaller (fun i x => (w i.1 i.2 x).2) (right z)
      (fun w => Uniform.reader Program.Frame.second w (fun _ _ => rfl))
    have m := (hl.add hy).div (N.const _ 2)
    have t := test r _ m (by
      intro i x
      have a := w i.1 i.2 x
      dsimp only [l,y];omega)
    have a₁ := N.ite t m hl
    have a₂ := N.ite t hy m
    simp only [PairProgram,nextPair,r,v,advance_search]
    exact ⟨a₁.pair a₂,a₁.program,a₂.program⟩
  exact h.smaller (fun i x => (w i (k i) x).2)
    (g.1.provides fun _ => (join.mp (Feeds.refl _)).2) (fun _ => g.2.2)

end SU8.Circuit
