import SU8.NormalizeDiv
import Mathlib.Tactic.Ring

/-! Integer Newton iteration for a scaled reciprocal.
The residue stays nonnegative. Above the rounding threshold,
each step squares the relative error up to a factor two. -/
namespace SU8.Division
set_option maxHeartbeats 900000

variable {n a b k T D X : ℕ}

def update (T D X : ℕ) := X*(2*T-D*X)/T

def gap (T D X : ℕ) := T-D*X

theorem update_gap (h : D*X ≤ T) :
    D*(X*(2*T-D*X)) + gap T D X * gap T D X = T*T := by
  let e := gap T D X
  have p : T = D*X + e := by dsimp [e,gap];omega
  change D*(X*(2*T-D*X))+e*e=T*T
  rw [show 2*T-D*X = D*X+2*e by omega,p]
  ring

theorem update_le (h : D*X ≤ T) (ht : 0 < T) : D*update T D X ≤ T := by
  have p := Nat.mul_le_mul_left D (Nat.div_mul_le_self (X*(2*T-D*X)) T)
  rw [← mul_assoc] at p
  exact Nat.le_of_mul_le_mul_right (p.trans ((Nat.le_add_right _ _).trans_eq (update_gap h))) ht

theorem rounding (h : D*X ≤ T) (ht : 0 < T) :
    gap T D (update T D X)*T ≤ gap T D X*gap T D X+D*T := by
  let a := X*(2*T-D*X)
  have b : a ≤ update T D X*T+T := by
    have k := Nat.mod_add_div a T
    have e := Nat.mod_lt a ht
    rw [Nat.mul_comm T] at k
    change a ≤ a/T*T+T
    omega
  have p := Nat.mul_le_mul_left D b
  rw [Nat.left_distrib,← mul_assoc D (update T D X) T] at p
  have q := update_gap h
  change D*a + _ = _ at q
  have v : gap T D (update T D X)*T + D*update T D X*T = T*T := by
    rw [← Nat.add_mul];unfold gap;rw [Nat.sub_add_cancel (update_le h ht)]
  omega

theorem contract (h : D*X ≤ T) (ht : 0 < T) (hd : 4*D ≤ T)
    (e : gap T D X ≤ 2*D) : gap T D (update T D X) ≤ 2*D := by
  have r := rounding h ht
  have u : gap T D X*gap T D X ≤ D*T :=
    (Nat.mul_le_mul e e).trans ((show 2*D*(2*D)=D*(4*D) by ring).le.trans
      (Nat.mul_le_mul_left _ hd))
  apply Nat.le_of_mul_le_mul_right _ ht
  rw [mul_assoc];omega

def accurate (T D X k : ℕ) :=
  gap T D X ≤ 2*D ∨ 2*gap T D X*2^(2^k) ≤ T

theorem advance (h : D*X ≤ T) (ht : 0 < T) (hd : 4*D ≤ T)
    (e : accurate T D X k) : accurate T D (update T D X) (k+1) := by
  rcases e with e|e
  · exact Or.inl (contract h ht hd e)
  by_cases m : gap T D (update T D X) ≤ 2*D
  · exact Or.inl m
  right
  have r := rounding h ht
  have g := Nat.mul_le_mul_right T (le_of_not_ge m)
  rw [mul_assoc] at g
  have q : gap T D (update T D X)*T ≤ 2*(gap T D X*gap T D X) := by omega
  apply Nat.le_of_mul_le_mul_right _ ht
  rw [pow_succ,Nat.mul_two,pow_add]
  calc
    _ = 2*(gap T D (update T D X)*T)*(2^(2^k)*2^(2^k)) := by ac_rfl
    _ ≤ 2*(2*(gap T D X*gap T D X))*(2^(2^k)*2^(2^k)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ q)
    _ = (2*gap T D X*2^(2^k))*(2*gap T D X*2^(2^k)) := by ac_rfl
    _ ≤ T*T := Nat.mul_le_mul e e

end SU8.Division
