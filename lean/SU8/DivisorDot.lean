import SU8.SignedExtension
import SU8.SheetProduct

/-! Each matrix entry requires two integer products. The same operation advances an
operand pair between the recursive calls. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
variable {i j h w : ℕ} {t : Bus} {s : State} {M N : Block}
def mul (n : ℕ) (a b : Sheet) := call (product n) a b

def dot (n : ℕ) (a b c d : Sheet) :=
  crop n (add n (mul n a c) (mul n b d))

theorem mul_eval {a b : Sheet} (e : val a t < 2^n) (f : val b t < 2^n) :
    val (mul n a b) t = val a t * val b t := by
  rw [mul,val_call,product_eval _ _ (by rw [pair_zero];exact e) (by rw [pair_one];exact f),
    pair_zero,pair_one]

theorem dot_eval {a b c d : Sheet} {u v : ℤ}
    (ha : val a t = bits n x) (hb : val b t = bits n y)
    (hc : val c t = bits n u) (hd : val d t = bits n v) :
    val (dot n a b c d) t = bits n (x*u+y*v) := by
  rw [dot,val_crop,val_add,mul_eval (ha.trans_lt (bits_lt _ _)) (hc.trans_lt (bits_lt _ _)),
    mul_eval (hb.trans_lt (bits_lt _ _)) (hd.trans_lt (bits_lt _ _)),
    ha,hb,hc,hd,bits_product,bits_product,bits_sum]

theorem widen_fee (m n i : ℕ) (e : m+1 ≤ n) :
    (widen m n i).fee ≤ 100*(n+1) := by simp [widen,negative];omega

theorem abs_fee (m i : ℕ) :
    (absWord m i).fee ≤ 120*(m+2) := by simp [absWord,negative];omega

theorem dot_fee (n : ℕ) (a b c d : Sheet) :
    (dot n a b c d).fee ≤
    2*(product n).fee + a.fee+b.fee+c.fee+d.fee + 35*(n+1) := by
  simp [dot,mul]
  omega

def triple (a b c : Sheet) := pair a (pair b c)
def quad (a b c d : Sheet) := pair a (triple b c d)
def five (a b c d e : Sheet) := pair a (quad b c d e)

theorem three_out (t : Bus) (a b c : Sheet) :
    let u := (triple a b c).run t
    u 0 = val a t ∧ u 1 = val b t ∧ u 2 = val c t := by
  simp only [triple]
  exact ⟨pair_zero _ _ _,(pair_one _ _ _).trans (val_pair _ _ _),
    (pair_next _ _ _ 1).trans (pair_one _ _ _)⟩

theorem five_out (t : Bus) (a b c d e : Sheet) :
    let u := (five a b c d e).run t
    u 0 = val a t ∧ u 1 = val b t ∧ u 2 = val c t ∧ u 3 = val d t ∧ u 4 = val e t := by
  obtain ⟨p,q,r⟩ := three_out t c d e
  simp only [five,quad]
  exact ⟨pair_zero _ _ _,(pair_one _ _ _).trans (val_pair _ _ _),
    (pair_next _ _ _ 1).trans ((pair_next _ _ _ 0).trans p),
    (pair_next _ _ _ 2).trans ((pair_next _ _ _ 1).trans q),
    (pair_next _ _ _ 3).trans ((pair_next _ _ _ 2).trans r)⟩

def size (r : ℕ) := 2*2^r

theorem size_gt (r : ℕ) : 2 ≤ size r := by
  have : 0 < (2:ℕ)^r := by positivity
  unfold size;omega

theorem size_next (r : ℕ) : size (r+1) = size r + size r := by
  unfold size;rw [pow_succ];ring

theorem denom (r : ℕ) : (4:ℤ)^(2^r:ℕ) = 2^size r := by
  rw [size,pow_mul]
  norm_num

end SU8.CommonDivisor
