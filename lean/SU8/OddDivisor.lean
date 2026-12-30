import SU8.DivisorRate

/-! Recover the signed final first operand from the accumulated matrix. For an odd
first input its magnitude is the required gcd. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
variable {i j h w : ℕ} {t : Bus} {s : State} {M N : Block}
open SU8.BitCost
open SU8.BitNetwork (Quasi)
def seedPair (n : ℕ) :=
  triple (const (headroom n+1) (2^headroom n)) (grab n 0) (grab n 1)

def runOdd (n : ℕ) : Sheet :=
  let w := span n
  .pipe (seedPair n) (.pipe (savePair (w+w) (solve n))
    (.pipe (applyRow w 1) (absWord (w-1) 0)))

theorem seedPair_eval (hn : 1 ≤ n) (a : t 0 < 2^n) (b : t 1 < 2^n) :
    Entry (headroom n) (span n+span n) ((seedPair n).run t) (beginAt (t 0) (t 1)) := by
  have p := (span_bounds hn).1
  have e : n ≤ span n+span n := by omega
  obtain ⟨k,i,j⟩ := three_out t (const (headroom n+1) (2^headroom n)) (grab n 0) (grab n 1)
  unfold seedPair
  constructor
  · rw [k,val_const,cut_eq (one_more _)]
    simp [bias,beginAt]
    have z : ((2^headroom n:ℕ):ℤ) = 2^headroom n := by push_cast;rfl
    rw [← z,Int.toNat_natCast]
  · rw [i,val_grab,cut_eq a,cut_mono a e,beginAt]
    exact (bits_nat (a.trans_le (Nat.pow_le_pow_right (by decide) e))).symm
  · rw [j,val_grab,cut_eq b,cut_mono b e,beginAt]
    exact (bits_nat (b.trans_le (Nat.pow_le_pow_right (by decide) e))).symm

theorem final_row (hn : 1 ≤ n) (a : t 0 < 2^n) (b : t 1 < 2^n)
    (odd : t 0 % 2 = 1) :
    let s := beginAt (t 0) (t 1)
    let y := (seedPair n).run t
    val (applyRow (span n) 1) ((savePair (span n+span n) (solve n)).run y) =
      bits (span n) (steps s (2^depth n)).x := by
  let s := beginAt (t 0) (t 1)
  have p : s.x%2=1 := by change ((t 0:ℕ):ℤ)%2=1;omega
  have u := seedPair_eval hn a b
  have z := jump_eval (headroom n) (depth n) _ s p (enough_start _ _ _)
    (u.trimmed (Nat.le_add_right _ _))
  have f := block_ok p (depth n)
  have e := f.fst
  rw [denom,Block.topValue] at e
  have g := z.cat (b:=pair (grab (span n+span n) 1) (grab (span n+span n) 2))
  exact applyRow_eval (save_args u (solve n)) (size_gt _) g.a g.b f.limits.1 f.limits.2.1 e

theorem runOdd_eval (hn : 1 ≤ n) (a : t 0 < 2^n) (b : t 1 < 2^n) (odd : t 0%2=1) :
    val (runOdd n) t = Nat.gcd (t 0) (t 1) := by
  let z := (steps (beginAt (t 0) (t 1)) (2^depth n)).x
  have p := (span_bounds hn).1
  have q : z.natAbs = Nat.gcd (t 0) (t 1) := finish hn (depth_bounds hn).1 a b odd
  have l : z.natAbs < 2^(span n-1) :=
    q.trans_lt (((Nat.gcd_le_left _ (by omega)).trans_lt a).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have x : |z| < 2^(span n-1) := by
    have u : (z.natAbs:ℤ) < 2^(span n-1) := by exact_mod_cast l
    simpa using u
  simp only [runOdd,val_pipe]
  apply Eq.trans _ q
  apply absWord_eval _ x
  rw [show span n-1+1 = span n by omega]
  exact final_row hn a b odd

theorem runOdd_quasi : Quasi (fun n => (runOdd n).fee) := by
  have q := rescale (g:=fun n => span n+span n) product_quasi (by decide : 1 ≤ 32)
    (fun n hn => by have := span_bounds hn;dsimp;omega)
  apply ((solve_quasi.add (q.mul 2)).add (Quasi.linear 50000)).weaken
  intro n hn
  have a := apply_fee 1 (show 2 ≤ span n from size_gt _)
  have b := abs_fee (span n-1) 0
  have u := head_bound hn
  have v := span_bounds hn
  simp only [runOdd,seedPair,triple,savePair,fee_pipe,fee_cat,fee_pair,fee_grab,fee_const]
  omega

end SU8.CommonDivisor
