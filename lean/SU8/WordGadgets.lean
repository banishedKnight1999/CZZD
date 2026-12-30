import SU8.WordSheet

/-! Fixed arrangements of word transfers and scans. A pair is evaluated before
either output is read by its consumer. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}
def grab (n i : ℕ) : Sheet := .unit (.copy i 0 n)
def extract (n i d : ℕ) : Sheet := .unit (.copy i d n)
def const (n v : ℕ) : Sheet := .unit (.lit n v)
def left (n d : ℕ) (a : Sheet) : Sheet := .pipe a (.unit (.up n d))
def right (n d : ℕ) (a : Sheet) : Sheet := .pipe a (extract n 0 d)
def crop (n : ℕ) (a : Sheet) : Sheet := .pipe a (grab n 0)
def pair (a b : Sheet) : Sheet := .cat 1 a b
def call (f a b : Sheet) : Sheet := .pipe (pair a b) f
def add (n : ℕ) (a b : Sheet) : Sheet := call (.unit (.plus n)) a b
def sub (n : ℕ) (a b : Sheet) : Sheet := call (.unit (.minus n)) a b
def leq (n : ℕ) (a b : Sheet) : Sheet := call (.unit (.cmp n)) a b
def mux (n : ℕ) (c a b : Sheet) : Sheet :=
  .pipe (pair c (pair a b)) (.unit (.choose n))

theorem cut_lt (n v : ℕ) : cut n v < 2^n := Nat.mod_lt _ (by positivity)
theorem cut_eq {v : ℕ} (h : v < 2^n) : cut n v = v := Nat.mod_eq_of_lt h
theorem cut_mono {v : ℕ} (h : v < 2^n) (e : n ≤ m) :
    cut m v = v := cut_eq (h.trans_le (Nat.pow_le_pow_right (by decide) e))

@[simp] theorem cut_cut (n v : ℕ) : cut n (cut n v) = cut n v :=
  cut_eq (cut_lt _ _)

@[simp] theorem cut_zero (n : ℕ) : cut n 0 = 0 := cut_eq (by positivity)

variable (a b c : Sheet) (x : Bus)

@[simp] theorem pair_zero : (pair a b).run x 0 = val a x := by
  rw [pair,Sheet.run];rfl

theorem pair_next (j : ℕ) : (pair a b).run x (j+1) = b.run x j := by
  simp [pair,Sheet.run,merge]

@[simp] theorem pair_one : (pair a b).run x 1 = val b x := pair_next a b x 0

@[simp] theorem val_pair : val (pair a b) x = val a x := pair_zero a b x

@[simp] theorem val_unit (u : UnitOp) : val (.unit u) x = u.eval x := by
  rw [val,Sheet.run];rfl

theorem val_pipe : val (.pipe a b) x = val b (a.run x) := by rw [val,Sheet.run];rfl

theorem val_call (f : Sheet) : val (call f a b) x = val f ((pair a b).run x) :=
  val_pipe _ _ _

@[simp] theorem val_grab (n i : ℕ) : val (grab n i) x = cut n (x i) := by
  simp [grab,UnitOp.eval]

@[simp] theorem val_const (n v : ℕ) : val (const n v) x = cut n v := by
  rw [const,val_unit];rfl

@[simp] theorem val_extract (n i d : ℕ) :
    val (extract n i d) x = cut n (x i/2^d) := by rw [extract,val_unit];rfl

@[simp] theorem val_left (n d : ℕ) :
    val (left n d a) x = 2^d*cut n (val a x) := by rw [left,val_pipe,val_unit];rfl

@[simp] theorem val_right (n d : ℕ) :
    val (right n d a) x = cut n (val a x / 2^d) := by rw [right,val_pipe,val_extract];rfl

@[simp] theorem val_crop (n : ℕ) : val (crop n a) x = cut n (val a x) := by
  rw [crop,val_pipe,val_grab];rfl

@[simp] theorem val_add (n : ℕ) :
    val (add n a b) x = cut n (val a x) + cut n (val b x) := by
  simp [add,val_call,UnitOp.eval]

@[simp] theorem val_sub (n : ℕ) :
    val (sub n a b) x = cut n (val a x) - cut n (val b x) := by
  simp [sub,val_call,UnitOp.eval]

@[simp] theorem val_leq (n : ℕ) :
    val (leq n a b) x = (decide (cut n (val a x) ≤ cut n (val b x))).toNat := by
  simp [leq,val_call,UnitOp.eval]

@[simp] theorem val_mux (n : ℕ) :
    val (mux n c a b) x =
      if (val c x).testBit 0 then cut n (val a x) else cut n (val b x) := by
  rw [mux,val_pipe,val_unit,UnitOp.eval,pair_zero,pair_one,val_pair]
  have t : (pair c (pair a b)).run x 2 = val b x :=
    (pair_next _ _ x 1).trans (pair_one a b x)
  rw [t]

@[simp] theorem bit0 (b : Bool) : b.toNat.testBit 0 = b := by cases b <;> rfl

end SU8.Board
