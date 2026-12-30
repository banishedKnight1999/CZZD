import SU8.WordTurn

/-! A transform level stores the even and odd transforms in adjacent arrays. The
wiring for both halves is a function of public indices. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.BinaryTransform
variable {x : Bus} {p q : ℕ}
def ArrayOf {n : ℕ} (z : Bus) (l : ℕ) (f : ℕ → Word n) :=
  ∀ i, i < l → z i = (f i).val

def lane (n pow i : ℕ) := Sheet.pipe (grab (n+1) i) (turnBox n pow)

theorem lane_eval (hn : 0 < n) (a : Word n) (u : x j = a.val) (r : ℕ) :
    val (lane n r j) x = ((2:Word n)^r*a).val := by
  rw [lane,val_pipe]
  apply turn_eval hn
  change val (grab _ _) x = _
  simp [u,cut_eq (spare (small a))]

theorem lane_fee (hn : 0 < n) (r j : ℕ) : (lane n r j).fee ≤ 422*(n+5) := by
  have := turn_fee hn r
  simp [lane];omega

def combine (n s r j : ℕ) :=
  let i := if j < 2^s then j else j-2^s
  call (if j < 2^s then plusBox n else minusBox n)
    (grab (n+1) i) (lane n (r*i) (2^s+i))

theorem combine_fee (hn : 0 < n) (s r j : ℕ) :
    (combine n s r j).fee ≤ 630*(n+5) := by
  have a := plus_fee n
  have b := minus_fee n
  by_cases e : j < 2^s
  · have := lane_fee hn (r*j) (2^s+j)
    simp [combine,e];omega
  have := lane_fee hn (r*(j-2^s)) (2^s+(j-2^s))
  simp [combine,e];omega

theorem call_plus {a b : Sheet} {u v : Word n}
    (p : val a x = u.val) (q : val b x = v.val) :
    val (call (plusBox n) a b) x = (u+v).val := by
  rw [val_call,plus_eval,pair_zero,pair_one,p,q,plus_val]
  · rw [pair_zero,p];exact small _
  rw [pair_one,q];exact small _

theorem call_minus {a b : Sheet} {u v : Word n}
    (p : val a x = u.val) (q : val b x = v.val) :
    val (call (minusBox n) a b) x = (u-v).val := by
  rw [val_call,minus_eval,pair_zero,pair_one,p,q,minus_val]
  · rw [pair_zero,p];exact small _
  rw [pair_one,q];exact small _

theorem combine_eval (hn : 0 < n) (r : ℕ) {a b : ℕ → Word n}
    (ha : ArrayOf x (2^k) a) (hb : ArrayOf (fun i => x (2^k+i)) (2^k) b)
    (hj : j < 2^(k+1)) :
    val (combine n k r j) x = (butterfly k (2^r) a b j).val := by
  have u (i : ℕ) (hi : i < 2^k) : val (grab (n+1) i) x = (a i).val := by
    rw [val_grab,ha _ hi,cut_eq (spare (small _))]
  have v (i : ℕ) (hi : i < 2^k) :
      val (lane n (r*i) (2^k+i)) x = (((2:Word n)^r)^i*b i).val := by
    rw [← pow_mul]
    exact lane_eval hn _ (hb i hi) _
  by_cases e : j < 2^k
  · simpa only [combine,butterfly,if_pos e] using call_plus (u _ e) (v _ e)
  have d : j-2^k < 2^k := by rw [pow_succ] at hj;omega
  simpa only [combine,butterfly,if_neg e] using call_minus (u _ d) (v _ d)

end SU8.Board
