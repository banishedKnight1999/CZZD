import SU8.SheetGrammar

/-! The allowance for a subcircuit scales with its own fee. At a fork the allowances
add, even when both children call the same recursive program. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
def Covers (u : ℕ) (a : Sheet) (r : Built) :=
  r.output = a ∧ r.time ≤ u*(a.fee+1)

def Provided (s : World) (i : s.Input) (u : ℕ) (prev : ℕ → Built) :=
  ∀ j, s.accept i j → Covers u (s.prior i j) (prev j)

def Gen (s : World) (f : Family s) :=
  ∃ p : Pattern s.Key, ∃ A, Light A ∧
    ∀ i u prev, Provided s i u prev →
      Covers (u+A (s.size i)) (f i) (p.run (s.env i) prev)

variable {u v j k t : ℕ} {l r : Built} {z y : Sheet}

theorem Covers.weaken (h : Covers u z l) (e : u ≤ v) : Covers v z l :=
  ⟨h.1,h.2.trans (Nat.mul_le_mul_right _ e)⟩

theorem Covers.extra (h : Covers u z l) (e : u+k ≤ v) : Covers v z (l.extra k) := by
  refine ⟨h.1,?_⟩
  apply le_trans _ (Nat.mul_le_mul_right (z.fee+1) e)
  rw [add_mul]
  exact Nat.add_le_add h.2 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem sum_charge (a : Covers u z l) (b : Covers v y r) (h : u ≤ t) (e : v ≤ t)
    (d : z.fee+y.fee+2 ≤ j) : l.time+r.time ≤ t*j := by
  apply (Nat.add_le_add (a.weaken h).2 (b.weaken e).2).trans
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem Covers.cat (a : Covers u z l) (b : Covers v y r)
    (h : u ≤ t) (e : v ≤ t) (d : t+k ≤ j) :
    Covers j (.cat n z y) (Built.cat n l r k) := by
  refine ⟨by simp only [Built.cat,a.1,b.1],?_⟩
  let size := (Sheet.cat n z y).fee+1
  have p : z.fee+y.fee+2 ≤ size := by rw [show size = z.fee+y.fee+max 1 n+1 by rfl];omega
  apply le_trans _ (Nat.mul_le_mul_right size d)
  rw [add_mul]
  exact Nat.add_le_add (sum_charge a b h e p) (Nat.le_mul_of_pos_right _ (by omega))

theorem Covers.pipe (a : Covers u z l) (b : Covers v y r)
    (h : u ≤ t) (e : v ≤ t) (d : t+1 ≤ j) :
    Covers j (.pipe z y) (Built.pipe l r) := by
  refine ⟨by simp only [Built.pipe,a.1,b.1],?_⟩
  apply le_trans _ (Nat.mul_le_mul_right ((Sheet.pipe z y).fee+1) d)
  rw [add_mul]
  exact Nat.add_le_add (sum_charge a b h e le_rfl)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem Gen.congr (p : Gen s f) (e : ∀ i, f i = g i) : Gen s g := funext e ▸ p

theorem Gen.empty (s : World) : Gen s (fun _ => .empty) := by
  refine ⟨.empty,_,Light.lit 1,fun _ _ _ _ => ?_⟩
  simp [Covers,Pattern.run,Sheet.fee]

end SU8.Generator
