import SU8.ScaleSheet

/-! Common scaling of the dividend and divisor places the latter in the upper half
of its range without changing the quotient. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.Division
open SU8.BitNetwork (Quasi)
variable {x : Bus} {a b c : ℕ}
def normalizer (n : ℕ) : ℕ → Sheet
  | 0 => pair (grab (2*n) 0) (grab (2*n) 1)
  | k+1 => .pipe (slide n k) (normalizer n k)

theorem norm_eval (v : Valid n (x 0) (x 1)) (k : ℕ) :
    readPair ((normalizer n k).run x) = Division.normalize n k (x 0) (x 1) := by
  induction k generalizing x with
  | zero =>
    have u : x 0 < 2^(2*n) := by rw [two_mul];exact v.bound
    have w := v.upper.trans_le (Nat.pow_le_pow_right (by decide) (show n ≤ 2*n by omega))
    simp [normalizer,Division.normalize,cut_eq u,cut_eq w]
  | succ k ih =>
    have a := congrArg Prod.fst (slide_eval v k)
    have b := congrArg Prod.snd (slide_eval v k)
    dsimp only [readPair] at a b
    rw [normalizer,Sheet.run,ih,a,b,Division.normalize]
    rw [a,b]
    exact (v.step k).1

theorem norm_fee (n k : ℕ) : (normalizer n k).fee ≤ (k+1)*(410*(n+1)) := by
  induction k with
  | zero => simp [normalizer];omega
  | succ k ih =>
    have := slide_fee n k
    rw [normalizer,fee_pipe,Nat.succ_mul];omega

theorem norm_quasi : Quasi (fun n => (normalizer n (rounds n)).fee) := by
  have a := (Quasi.linear 410).add (Quasi.constant 410)
  apply (a.log.add a).weaken
  intro n _
  apply (norm_fee n _).trans
  exact le_of_eq (by ring)

theorem large (hn : 1 ≤ n) (h : a ≤ 2*unit n) : a < 2^(16*n) := by
  apply h.trans_lt
  rw [unit,mul_comm,← pow_succ]
  exact Nat.pow_lt_pow_right (by decide) (by unfold precision;omega)

theorem wide_mul {s t : Sheet} (h : val s x < 2^n) (g : val t x < 2^n) :
    val (call (product n) s t) x = val s x * val t x := by
  rw [val_call,product_eval] <;> simp [h,g]

def feeDiv (n : ℕ) := (product (16*n)).fee+5000*(n+1)
theorem feeDiv_quasi : Quasi feeDiv := by
  apply ((product_quasi.scale (by decide : 1 ≤ 16)).add
    ((Quasi.linear 5000).add (Quasi.constant 5000))).weaken
  intro n _
  unfold feeDiv
  omega

end SU8.Board
