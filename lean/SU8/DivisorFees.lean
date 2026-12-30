import SU8.DivisorJump

/-! Cost of the two nonrecursive matrix operations. All transfers of old and new
digits are counted. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
variable {i j h w : ℕ} {t : Bus} {s : State} {M N : Block}
theorem apply_fee (i : ℕ) (e : 2 ≤ w) :
    (applyRow w i).fee ≤ 2*(product (w+w)).fee + 600*(w+1) := by
  have a := widen_fee (w+1) (w+w) i (by omega)
  have b := widen_fee (w+1) (w+w) (i+1) (by omega)
  have d := dot_fee (w+w) (widen (w+1) (w+w) i) (widen (w+1) (w+w) (i+1))
    (grab (w+w) 5) (grab (w+w) 6)
  simp only [applyRow,fee_right,fee_grab] at d ⊢
  omega

theorem mixed_fee (w i j : ℕ) :
    (mixed w i j).fee ≤ 2*(product (w+w+2)).fee + 1600*(w+1) := by
  let v := widen (w+1) (w+w+2)
  have a (q : ℕ) : (v q).fee ≤ 100*(w+w+2+1) := widen_fee _ _ _ (by omega)
  apply (dot_fee _ _ _ _ _).trans
  change 2*(product (w+w+2)).fee + (v i).fee + (v (i+1)).fee +
    (v j).fee + (v (j+2)).fee + _ ≤ _
  have := a i
  have := a (i+1)
  have := a j
  have := a (j+2)
  omega

theorem advance_fee (h : ℕ) (e : 2 ≤ w) :
    (advance h w).fee ≤ 4*(product (w+w)).fee + 1500*(w+1)+h := by
  have a := apply_fee 1 e
  have b := apply_fee 3 e
  simp only [advance,triple,fee_pair,fee_grab]
  omega

theorem fuse_fee (h w : ℕ) :
    (fuse h w).fee ≤ 8*(product (w+w+2)).fee + 7000*(w+1)+h := by
  have := mixed_fee w 1 5
  have := mixed_fee w 1 6
  have := mixed_fee w 3 5
  have := mixed_fee w 3 6
  simp only [fuse,five,quad,triple,fee_pair,fee_grab]
  omega

def charge (w : ℕ) :=
  4*(product (w+w)).fee + 8*(product (w+w+2)).fee + 10000*(w+1)

theorem combine_fee (h : ℕ) (a : Sheet) (e : 2 ≤ w) :
    (combineBlocks h w a).fee ≤ 2*a.fee + charge w + 2*h := by
  have u := advance_fee h e
  have v := fuse_fee h w
  have j := many_fee (n:=4) (w:=w+2+1) (fun i => grab (w+2) (i+1)) (fun _ _ => le_rfl)
  simp only [combineBlocks,savePair,keepBlock,fee_cat,fee_pair,fee_pipe,fee_grab,charge]
  omega

end SU8.CommonDivisor
