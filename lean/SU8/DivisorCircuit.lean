import SU8.DivisorReduce

/-! A uniform greatest common divisor circuit for arbitrary pairs, including the two
zero inputs. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
variable {i j h w : ℕ} {t : Bus} {s : State} {M N : Block}
open SU8.BitCost
open SU8.BitNetwork (Quasi)
def digits (n : ℕ) := Nat.log 2 n+1

def reducePair (n : ℕ) :=
  let a := triple (grab n 0) (grab n 1) (const 1 1)
  Sheet.pipe a (strip n (2*n) (digits n))

def gcdSheet (n : ℕ) : Sheet :=
  mux n (common n) (const 1 0) (.pipe (reducePair n) (complete n))

theorem digits_size (hn : 1 ≤ n) : n < 2^digits n ∧ 2^digits n ≤ 2*n := by
  refine ⟨Nat.lt_pow_succ_log_self (by decide) _,?_⟩
  rw [digits,pow_succ]
  have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  omega

theorem reduce_eval (hn : 1 ≤ n) (a : t 0 < 2^n) (b : t 1 < 2^n)
    (u : ¬(2^n ∣ t 0 ∧ 2^n ∣ t 1)) :
    let v := (reducePair n).run t
    Limited n (2*n) 1 v ∧ measure v = Nat.gcd (t 0) (t 1) := by
  obtain ⟨i,j,k⟩ := three_out t (grab n 0) (grab n 1) (const 1 1)
  rw [val_grab,cut_eq a] at i
  rw [val_grab,cut_eq b] at j
  rw [val_const,cut_eq (by decide : 1 < 2^1)] at k
  have h := digits_size hn
  have r : Limited n (2*n) (2^digits n) ((triple (grab n 0) (grab n 1) (const 1 1)).run t) := by
    refine ⟨i.trans_lt a,j.trans_lt b,⟨0,k,by omega⟩,?_⟩
    rw [i,j]
    have v := pow_dvd_pow (2:ℕ) h.1.le
    exact fun g => u ⟨v.trans g.1,v.trans g.2⟩
  obtain ⟨l,m⟩ := strip_eval r
  rw [reducePair,Sheet.run]
  refine ⟨l,m.trans ?_⟩
  rw [measure,i,j,k,one_mul]

theorem gcdSheet_eval (hn : 1 ≤ n) (a : t 0 < 2^n) (b : t 1 < 2^n) :
    val (gcdSheet n) t = Nat.gcd (t 0) (t 1) := by
  rw [gcdSheet,val_mux]
  by_cases e : 2^n ∣ t 0 ∧ 2^n ∣ t 1
  · rw [if_pos ((common_eval _ _).mpr e),val_const,cut_zero,cut_zero,eq_comm,
      Nat.gcd_eq_zero_iff]
    exact ⟨(cut_eq a).symm.trans (Nat.dvd_iff_mod_eq_zero.mp e.1),
      (cut_eq b).symm.trans (Nat.dvd_iff_mod_eq_zero.mp e.2)⟩
  obtain ⟨l,g⟩ := reduce_eval hn a b e
  rw [if_neg (mt (common_eval _ _).mp e),val_pipe,complete_eval hn l,g,cut_eq (gcd_size a b)]

theorem gcdSheet_quasi : Quasi (fun n => (gcdSheet n).fee) := by
  have p : Quasi (fast 30000 1) := ⟨30000,1,fun _ _ => le_rfl⟩
  apply (complete_quasi.add p).weaken
  intro n hn
  have t := strip_fee (digits_size hn).2 (by omega : n ≤ 2*n)
  have s := Nat.log_le_self 2 n
  simp [gcdSheet,reducePair,triple,common,fast,digits] at t ⊢
  nlinarith

end SU8.CommonDivisor
