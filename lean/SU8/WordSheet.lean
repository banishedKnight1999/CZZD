import SU8.Netlist
import SU8.BitSubtract

/-! Circuits on arrays of words with fixed offsets and widths.
The cost includes copying the output. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}
abbrev Bus := ℕ → ℕ

def cut (n x : ℕ) := x % 2^n

inductive UnitOp
  | copy (lane offset width : ℕ)
  | lit (width value : ℕ)
  | up (width places : ℕ)
  | plus (width : ℕ)
  | minus (width : ℕ)
  | cmp (width : ℕ)
  | choose (width : ℕ)
  | lut (t : Net.Table)

def UnitOp.eval (u : UnitOp) (x : Bus) : ℕ :=
  match u with
  | .copy i d b => cut b (x i / 2^d)
  | .lit b v => cut b v
  | .up b d => 2^d * cut b (x 0)
  | .plus b => cut b (x 0) + cut b (x 1)
  | .minus b => cut b (x 0) - cut b (x 1)
  | .cmp b => (decide (cut b (x 0) ≤ cut b (x 1))).toNat
  | .choose b => if (x 0).testBit 0 then cut b (x 1) else cut b (x 2)
  | .lut t => (t.apply ((x 0).testBit 0) ((x 1).testBit 0)).toNat

def UnitOp.fee : UnitOp → ℕ
  | .copy _ _ b | .lit b _ => b+1
  | .up b d => b+d+1
  | .plus b | .minus b | .cmp b => 20*(b+1)
  | .choose b => 5*(b+1)
  | .lut _ => 2

inductive Sheet
  | empty
  | unit (u : UnitOp)
  | cat (n : ℕ) (a b : Sheet)
  | pipe (a b : Sheet)

def pack (a : ℕ) : Bus := fun i => if i = 0 then a else 0

def merge (n : ℕ) (a b : Bus) : Bus :=
  fun i => if i < n then a i else b (i-n)

def Sheet.run (x : Bus) : Sheet → Bus
  | .empty => fun _ => 0
  | .unit u => pack (u.eval x)
  | .cat n a b => merge n (a.run x) (b.run x)
  | .pipe a b => b.run (a.run x)

def Sheet.fee : Sheet → ℕ
  | .empty => 0
  | .unit u => u.fee
  | .cat n a b => a.fee + b.fee + max 1 n
  | .pipe a b => a.fee + b.fee + 1

def val (a : Sheet) (x : Bus) := a.run x 0

def spread (f : ℕ → Sheet) : ℕ → ℕ → Sheet
  | 0, _ => .empty
  | n+1, j => .cat 1 (f j) (spread f n (j+1))

def many (n : ℕ) (f : ℕ → Sheet) : Sheet := spread f n 0

theorem many_next (f : ℕ → Sheet) (n : ℕ) :
    many (n+1) f = .cat 1 (f 0) (many n (fun i => f (i+1))) := by
  have h (m j : ℕ) : spread f m (j+1) = spread (fun i => f (i+1)) m j := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih => rw [spread,spread,ih]
  rw [many,spread,h];rfl

theorem many_apply (f : ℕ → Sheet) (x : Bus) (h : j < n) :
    (many n f).run x j = val (f j) x := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rw [many_next,Sheet.run];rfl
    | succ j =>
      rw [many_next,Sheet.run,merge,if_neg (by omega)]
      exact ih _ (by omega : j < n)

theorem many_fee (f : ℕ → Sheet) (h : ∀ j, j < n → (f j).fee ≤ w) :
    (many n f).fee ≤ n*(w+1) := by
  induction n generalizing f with
  | zero => simp [many,spread,Sheet.fee]
  | succ n ih =>
    have e := ih (fun j => f (j+1)) (fun j hj => h _ (by omega))
    have b := h 0 (by omega)
    rw [many_next,Sheet.fee,Nat.succ_mul]
    omega

attribute [local simp] UnitOp.eval UnitOp.fee

end SU8.Board
