import SU8.RegisterTests

/-! Compute the most significant occupied bit by halving. One branch is evaluated at
each level, retaining the skipped length as an offset. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.Division
open SU8.BitNetwork (Quasi)
variable {x : Bus} {a b c : ℕ}
def halfSelect (m : ℕ) :=
  let t := threshold (m+m) (2^m)
  pair (mux m t (extract m 0 m) (grab m 0))
    (mux m t (const m m) (const m 0))

theorem half_eval (hm : 0 < m) (h : x 0 < 2^(m+m)) :
    (halfSelect m).run x 0 < 2^m ∧
    (halfSelect m).run x 1 < 2^m ∧
    Nat.log 2 ((halfSelect m).run x 0) + (halfSelect m).run x 1 = Nat.log 2 (x 0) := by
  have t := threshold_eval h (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show m < m+m by omega))
  have a := plus_split h
  have p := Nat.lt_two_pow_self (n:=m)
  simp only [halfSelect,pair_zero,pair_one,val_mux,t,bit0,decide_eq_true_eq,val_extract,
    val_grab,val_const,cut_cut,cut_eq a,cut_eq p,cut_zero]
  split
  next e => exact ⟨a,p,split_log e⟩
  next e =>
    have g := lt_of_not_ge e
    exact ⟨cut_lt _ _,by positivity,by rw [cut_eq g,add_zero]⟩

def logAt : ℕ → Sheet
  | 0 => const 1 0
  | k+1 =>
    let m := 2^k
    .pipe (halfSelect m) (add m (logAt k) (grab m 1))

theorem logAt_eval (k : ℕ) (h : x 0 < 2^(2^k:ℕ)) : val (logAt k) x = Nat.log 2 (x 0) := by
  induction k generalizing x with
  | zero =>
    have e : x 0 = 0 ∨ x 0 = 1 := by simp at h;omega
    rcases e with e|e <;> simp [e,logAt]
  | succ k ih =>
    rw [pow_succ,mul_two] at h
    obtain ⟨a,b,c⟩ := half_eval (by positivity) h
    rw [logAt,val_pipe,val_add,ih a,val_grab,cut_cut,cut_eq b,
      cut_eq ((Nat.log_le_self _ _).trans_lt a)]
    exact c

theorem half_fee (m : ℕ) : (halfSelect m).fee ≤ 150*(m+1) := by
  have := threshold_cost (m+m) (2^m)
  simp [halfSelect];omega

theorem logAt_fee (k : ℕ) : (logAt k).fee ≤ 400*2^k := by
  induction k with
  | zero => simp [logAt]
  | succ k ih =>
    have := half_fee (2^k)
    have a : 0 < (2:ℕ)^k := by positivity
    rw [logAt,fee_pipe,fee_add,fee_grab,pow_succ]
    omega

def logarithm (n : ℕ) := logAt (rounds n)

theorem logarithm_eval (h : x 0 < 2^n) :
    val (logarithm n) x = Nat.log 2 (x 0) :=
  logAt_eval _ (growPow h (rounds_gt n).le)

theorem logarithm_quasi : Quasi (fun n => (logarithm n).fee) := by
  apply (Quasi.linear 800).weaken
  intro n hn
  have := rounds_top hn
  exact (logAt_fee _).trans (by omega)

end SU8.Board
