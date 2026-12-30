import SU8.PowerSheet
import SU8.RegisterSyntax

/-! Zero and one are represented in ordinary integer registers. A conditional
branches on equality to one, including when its control is a general word. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.Division
open SU8.BitNetwork (Quasi)
variable {x : Bus} {a b c : ℕ}
open SU8.Program

def test (n : ℕ) (a : Sheet) :=
  let u := const n 1
  call (.unit (.lut (Net.truth (· && ·)))) (leq n a u) (leq n u a)

theorem bit_test (hn : 1 ≤ n) {a : Sheet} (ha : val a x < 2^n) :
    val (test n a) x = (val a x == 1).toNat := by
  have b : 1 < (2:ℕ)^n := Nat.one_lt_two_pow (by omega)
  simp only [test,val_call,val_unit,UnitOp.eval,pair_zero,pair_one,val_leq,val_const,
    cut_cut,cut_eq b,cut_eq ha,bit0,Net.truth_eval]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact le_antisymm_iff.symm

theorem test_fee (n : ℕ) (a : Sheet) :
    (test n a).fee ≤ 2*a.fee + 55*(n+1) := by
  simp [test,UnitOp.fee];omega

def choose (n : ℕ) (c a b : Sheet) := mux n (test n c) a b

theorem choose_eval (hn : 1 ≤ n) {a b c : Sheet} (hc : val c x < 2^n)
    (ha : val a x < 2^n) (hb : val b x < 2^n) :
    val (choose n c a b) x = if val c x = 1 then val a x else val b x := by
  rw [choose,val_mux,bit_test hn hc,bit0,cut_eq ha,cut_eq hb]
  simp only [beq_iff_eq]

def truth (n : ℕ) (t : Net.Table) :=
  call (.unit (.lut t)) (test n (grab n 0)) (test n (grab n 1))

theorem truth_eval (hn : 1 ≤ n) (t : Net.Table) (h : x 0 < 2^n) (g : x 1 < 2^n) :
    val (truth n t) x = (t.apply (x 0 == 1) (x 1 == 1)).toNat := by
  have a : val (grab n 0) x < 2^n := by rw [val_grab];exact cut_lt _ _
  have b : val (grab n 1) x < 2^n := by rw [val_grab];exact cut_lt _ _
  rw [truth,val_call,val_unit,UnitOp.eval,pair_zero,pair_one,bit_test hn a,
    bit_test hn b,bit0,bit0,val_grab,val_grab,cut_eq h,cut_eq g]

theorem truth_fee (n : ℕ) (t : Net.Table) :
    (truth n t).fee ≤ 125*(n+1) := by
  have h := test_fee n (grab n 0)
  have g := test_fee n (grab n 1)
  simp only [fee_grab] at h g
  rw [truth,fee_call,fee_unit,UnitOp.fee]
  omega

end SU8.Board
