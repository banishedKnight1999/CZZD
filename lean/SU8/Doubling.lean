import SU8.CompilerCost

/-! Charge every visited precision, including the successful one.
The tariff msw is that of the external root-isolation theorem. -/
open SU8.BitCost SU8.Compiler
namespace SU8.Doubling
set_option maxHeartbeats 900000

def rounds (t : ℕ) := List.range (Nat.log 2 t + 2)

theorem last (t : ℕ) : ∃ i ∈ rounds t, t < 2^i :=
  ⟨Nat.log 2 t + 1,List.mem_range.mpr (by omega),Nat.lt_pow_succ_log_self (by decide) _⟩

theorem width {t i : ℕ} (ht : 1 ≤ t) (hi : i ∈ rounds t) : 2^i ≤ 2*t := by
  have h : i < Nat.log 2 t + 2 := List.mem_range.mp hi
  calc
    2^i ≤ 2^(Nat.log 2 t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2*t := by rw [pow_succ', Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
                  exact Nat.pow_log_le_self _ (by omega)

theorem pay {α : Type} (done : α → Bool) (cost : α → ℕ) (l : List α) :
    scanBill done cost l ≤ (l.map cost).sum := by
  induction l with
  | nil => simp [scanBill]
  | cons a l ih =>
    rw [scanBill,List.map_cons,List.sum_cons]
    exact Nat.add_le_add_left (by split; exact Nat.zero_le _; exact ih) _

/-- G extra operations of width at most G*(v+κ) may accompany each call. -/
def price (A e n G v i : ℕ) :=
  (G+1)*fast A e (msw n v (2^i)+G*(v+2^i))

def factor (n G D : ℕ) := n^3+n^2+n*(2*D)+G*(1+2*D)+1

theorem per_round (A e n G : ℕ) {D v i : ℕ} (hd : 1 ≤ D) (hv : 1 ≤ v)
    (hi : i ∈ rounds (D*v)) :
    price A e n G v i ≤ (G+1)*fast A e (factor n G D * v) := by
  apply Nat.mul_le_mul_left
  apply fast_mono
  have h := width (Nat.mul_pos hd hv) hi
  have u : n^3 ≤ n^3*v := Nat.le_mul_of_pos_right _ hv
  unfold factor msw
  calc
    _ ≤ n^3*v+n^2*v+n*(2*(D*v))+G*(v+2*(D*v)) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right u _) (Nat.mul_le_mul_left n h))
        (Nat.mul_le_mul_left G (Nat.add_le_add_left h v))
    _ ≤ _ := by ring_nf;omega

def constant (A e n G D : ℕ) :=
  (Nat.log 2 D+3)*(G+1)*(A*factor n G D*(Nat.log 2 (factor n G D)+2)^e)

theorem cost (A e n G : ℕ) {D v : ℕ} (hd : 1 ≤ D) (hv : 1 ≤ v) (done : ℕ → Bool) :
    scanBill done (price A e n G v) (rounds (D*v)) ≤ fast (constant A e n G D) (e+1) v := by
  have l : (rounds (D*v)).length ≤ (Nat.log 2 D+3)*(Nat.log 2 v+1) := by
    rw [rounds,List.length_range]
    have h := log_scale hd hv
    nlinarith
  have w := fast_scale A e (C:=factor n G D) (by unfold factor;omega) hv
  refine (pay _ _ _).trans ((sum_cap (fun _ => per_round A e n G hd hv)).trans ?_)
  exact (Nat.mul_le_mul l (Nat.mul_le_mul_left _ w)).trans (le_of_eq (by
    unfold constant fast
    rw [pow_succ];ring))

end SU8.Doubling
