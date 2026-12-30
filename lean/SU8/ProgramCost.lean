import SU8.PolynomialProgram

/-! Cost of preparing the two coefficient lists and finding the first
positive residual. Constants depend on the fixed formulas and tariffs. -/
open SU8.BitCost SU8.Compiler SU8.RootScan Polynomial
noncomputable section
namespace SU8.PolynomialProgram
set_option maxHeartbeats 1000000

variable {ι : Type} (b : Program ι)

def signInput (x : ι → ℤ) := (F b).map (MvPolynomial.eval x)

def scan (C v : ℕ) (x : ι → ℤ) (l : List RootScan.Stream) :=
  select (k b) C (H b*v) (signInput b x) l

def steps (A e G C v : ℕ) (x : ι → ℤ) (l : List RootScan.Stream) :=
  price A e v (P b) + price A e v (F b) +
    RootScan.cost A e 294 G (k b) C (H b*v) (signInput b x) l

def coefficient (A e G C : ℕ) :=
  budget A e (P b) + budget A e (F b) +
    factor A e 294 G (k b) C * H b * (Nat.log 2 (H b)+2)^(e+1)

theorem increase (A e v : ℕ) : fast A e v ≤ fast A (e+1) v := by
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))

theorem uniform_cost (A e G C : ℕ) {v : ℕ} (hv : 1 ≤ v) (x : ι → ℤ)
    (l : List RootScan.Stream) (hl : l.length ≤ 294) :
    steps b A e G C v x l ≤ fast (coefficient b A e G C) (e+1) v := by
  have h : 1 ≤ H b := Nat.succ_pos _
  have a := (charge (P b) A e hv).trans (increase _ _ _)
  have f := (charge (F b) A e hv).trans (increase _ _ _)
  have u := (RootScan.price A e 294 G (k b) C (Nat.mul_pos h hv) (signInput b x) hl).trans
    (fast_scale _ _ h hv)
  refine (Nat.add_le_add (Nat.add_le_add a f) u).trans (le_of_eq ?_)
  unfold coefficient fast
  ring

def costConstant (A e G C : ℕ) :=
  A+coefficient b A e G C*1792*(Nat.log 2 1792+2)^(e+1)

theorem input_cost (A e G C p L : ℕ) (x : ι → ℤ) (l : List RootScan.Stream)
    (hl : l.length ≤ 294) {setup : ℕ} (hs : setup ≤ fast A e (L+p+1)) :
    setup + steps b A e G C (32*p+1792) x l ≤ fast (costConstant b A e G C) (e+1) (L+p+1) :=
  combine_cost (by decide : 1 ≤ 1792) (proxy_width p)
    (uniform_cost b A e G C (by omega) x l hl) (hs.trans (increase _ _ _))

end SU8.PolynomialProgram
