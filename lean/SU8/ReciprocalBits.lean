import SU8.DivisionProof
import SU8.NormalizeBits

/-! Each integer reciprocal iteration uses two multiplications,
one subtraction and a fixed right shift. -/
open SU8.Division SU8.BitCost
namespace SU8.BitNetwork
set_option maxHeartbeats 950000

variable {I : Type} {s t : Bank I} {a b : I → ℕ} {c : Wire I} {n m : ℕ}

def fee (n : ℕ) := fast mulConstant 16 (16*n) + 640*n

theorem fee_le (n : ℕ) : 640*n ≤ fee n := Nat.le_add_left _ _

theorem large_product (hn : 1 ≤ n) (ha : Word s a) (hb : Word s b)
    (fa : Fits (16*n) a) (fb : Fits (16*n) b) :
    ∃ t, Run s (fee n) t ∧ Word t (fun x => a x*b x) := by
  obtain ⟨t,e,h⟩ := product (by omega) ha hb fa fb
  exact ⟨t,e.pad (Nat.le_add_right _ _),h⟩

theorem hold (hn : 1 ≤ n) (h : ∀ x, a x ≤ 2*Division.unit n) : Fits (16*n) a := by
  intro x
  apply (h x).trans_lt
  unfold Division.unit precision
  rw [mul_comm,← pow_succ]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem reciprocal_iteration (hn : 1 ≤ n) (ha : Word s a) (hb : Word s b)
    (fb : Fits n b) (hp : ∀ x, 0 < b x) (h : ∀ x, b x*a x ≤ Division.unit n) :
    ∃ t, Run s (3*fee n) t ∧ Word t (fun x => update (Division.unit n) (b x) (a x)) := by
  have f : Fits (16*n) a := hold hn fun x =>
    (Nat.le_mul_of_pos_left _ (hp x)).trans ((h x).trans (by omega))
  have g : Fits (16*n) (fun x => b x*a x) := hold hn fun x => (h x).trans (by omega)
  have w : Fits (16*n) (fun _ : I => 2*Division.unit n) := hold hn fun _ => le_rfl
  obtain ⟨u,e,p⟩ := large_product hn hb ha (fb.mono (by omega)) f
  obtain ⟨v,d,q,_⟩ := subtract (number u _) p w g
  obtain ⟨t,k,r⟩ := large_product hn (ha.mono (e.seq d)) q f (w.sub _)
  have := fee_le n
  exact ⟨t,((e.seq d).seq k).pad (by omega),r.div (precision n)⟩

theorem reciprocal_steps (hn : 1 ≤ n) (hb : Word s b)
    (fb : Fits n b) (hp : ∀ x, 0 < b x) (k : ℕ) :
    ∃ t, Run s (k*(3*fee n)) t ∧ Word t (fun x => step (Division.unit n) (b x) (first n) k) := by
  induction k with
  | zero => rw [Nat.zero_mul];exact ⟨s,.skip _,number s _⟩
  | succ k ih =>
    obtain ⟨u,e,p⟩ := ih
    obtain ⟨t,d,q⟩ := reciprocal_iteration hn p (hb.mono e) fb hp
      (fun x => step_le (first_le (fb x)) (unit_pos n) k)
    rw [Nat.succ_mul];exact ⟨t,e.seq d,q⟩

theorem quotient_guess (hn : 1 ≤ n) (ha : Word s a) (hb : Word s b)
    (h : ∀ x, Valid n (a x) (b x)) :
    ∃ t, Run s ((iterations n+2)*(3*fee n)+fee n) t ∧
      Word t (fun x => candidate n (a x) (b x)) := by
  obtain ⟨u,e,p⟩ := reciprocal_steps hn hb (fun x => (h x).upper)
    (fun x => (h x).pos) (iterations n+2)
  have f : Fits (n+n) a := fun x => (h x).bound
  have g : Fits (16*n) (fun x => inverse n (b x)) := hold hn fun x =>
    (Nat.le_mul_of_pos_left _ (h x).pos).trans ((inverse_bound (h x).upper).trans (by omega))
  obtain ⟨t,d,q⟩ := large_product hn (ha.mono e) p (f.mono (by omega)) g
  exact ⟨t,e.seq d,q.div (precision n)⟩

end SU8.BitNetwork
