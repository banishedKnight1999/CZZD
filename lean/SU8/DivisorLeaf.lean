import SU8.DivisorCounter

/-! A one-step block outputs the counter and four matrix entries. The fixed
additions of two extra bits keep signs unambiguous. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
variable {i j h w : ℕ} {t : Bus} {s : State} {M N : Block}
def change (h : ℕ) : Sheet :=
  mux 1 testEven (const 1 0) (switchRows h)

def leaf (h : ℕ) : Sheet :=
  five (countNext h)
    (mux 4 (change h) (const 4 0) (const 4 4))
    (mux 4 (change h) (const 4 4) (const 4 0))
    (mux 4 testEven (const 4 0) signPin)
    (mux 4 testEven (const 4 2) (const 4 1))

theorem change_eval (a : Entry h 2 t s) (e : Enough h 2 s) :
    (val (change h) t).testBit 0 = decide (s.y%2 ≠ 0 ∧ 0 < s.d) := by
  rw [change,val_mux,even_eval a]
  by_cases p : s.y%2=0
  · simp [p]
  · rw [if_neg (by simp [p]),show (cut 1 (val (switchRows h) t)).testBit 0 =
        (val (switchRows h) t).testBit 0 by simp [cut,Nat.testBit_mod_two_pow],
      switch_eval a e]
    simp [p]

theorem leaf_eval (h : ℕ) : Programmed h 0 (leaf h) := by
  intro t s _ e a
  change Entry h 2 t s at a
  change Enough h 2 s at e
  have q := change_eval a e
  have v := even_eval a
  have u := sign_eval a
  unfold leaf
  obtain ⟨g,p,b,c,d⟩ := five_out t (countNext h)
    (mux 4 (change h) (const 4 0) (const 4 4))
    (mux 4 (change h) (const 4 4) (const 4 0))
    (mux 4 testEven (const 4 0) signPin)
    (mux 4 testEven (const 4 2) (const 4 1))
  refine ⟨g.trans (counter_eval e a),p.trans ?_,b.trans ?_,c.trans ?_,d.trans ?_⟩
  all_goals
    simp only [val_mux,q,v,u,val_const,cut_eq (bits_lt _ _),size,pow_zero,mul_one,
      block,simple,decide_eq_true_eq]
    split_ifs <;> first | rfl | decide | omega

theorem leaf_fee (h : ℕ) : (leaf h).fee ≤ 5000*(h+1) := by
  simp only [leaf,change,countNext,signPin,quad,triple,five,switchRows,testEven,fee_pair,
    fee_leq,fee_mux,fee_add,fee_sub,fee_const,fee_grab]
  omega

end SU8.CommonDivisor
