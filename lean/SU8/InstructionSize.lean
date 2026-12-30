import SU8.GeneratePlan

/-! Every integer field in each generated instruction is paid for at its full width.
One tag accounts for one symbol from a fixed finite alphabet. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
open SU8.UniformCompiler SU8.BitCost
open SU8.BitNetwork (Quasi)
variable {L p k : ℕ}
def argBits : UnitOp → ℕ
  | .copy i d n => width n + width i + width d
  | .lit n i | .up n i => width n + width i
  | .plus n | .minus n | .cmp n | .choose n => width n
  | .lut _ => 0

def tokens : Sheet → ℕ
  | .empty => 1
  | .unit u => argBits u + 1
  | .cat n a b => tokens a + tokens b + width n + 1
  | .pipe a b => tokens a + tokens b + 1

def Written (b : Built) := tokens b.output ≤ b.time

theorem vacant_written (i : ℕ) : Written (vacant i) := le_rfl

theorem Written.extra {b : Built} (v : Written b) (t : ℕ) : Written (b.extra t) :=
  Nat.le_add_right_of_le v

theorem Written.cat {l r : Built} (a : Written l) (b : Written r)
    {j : ℕ} (h : width n+1 ≤ j) : Written (Built.cat n l r j) := by
  change tokens l.output+tokens r.output+width n+1 ≤ l.time+r.time+j
  rw [add_assoc (tokens l.output+_)]
  exact Nat.add_le_add (Nat.add_le_add a b) h

theorem Written.pipe {l r : Built} (a : Written l) (b : Written r) :
    Written (Built.pipe l r) :=
  Nat.add_le_add_right (Nat.add_le_add a b) _

theorem batch_written {f : ℕ → Built} (h : ∀ i, Written (f i)) (n i : ℕ) :
    Written (batch f n i) := by
  induction n generalizing i with
  | zero => exact vacant_written 0
  | succ n ih =>
    rw [batch]
    exact (h _).cat (ih _) (by rw [show width 1 = 1 by simp [width]];omega)

theorem descend_written {f : ℕ → Built} {g : ℕ → ℕ → (ℕ → Built) → Built}
    (h : ∀ i, Written (f i))
    (d : ∀ i j a, (∀ k, Written (a k)) → Written (g i j a))
    (n i : ℕ) : Written (descend f g n i) := by
  induction n generalizing i with
  | zero => exact (h i).extra _
  | succ n ih => exact (d n i _ ih).extra _

theorem written (p : Pattern K) (r : K → ℕ) (a : ℕ → Built) (h : ∀ k, Written (a k)) :
    Written (p.run r a) := by
  induction p generalizing a with
  | empty => exact vacant_written 0
  | atom o n i j =>
    have b := n.output r
    have c := i.output r
    have d := j.output r
    cases o <;> simp only [Written,Pattern.run,Tag.op,tokens,argBits] <;> omega
  | cat n _ _ x y => exact (x r a h).cat (y r a h) (Nat.add_le_add_right (n.output r) 1)
  | pipe _ _ x y => exact (x r a h).pipe (y r a h)
  | branch i j _ _ x y =>
    rw [Pattern.run]
    split
    · exact (x r a h).extra _
    exact (y r a h).extra _
  | many _ _ x => exact (batch_written (fun i => x (push r i) a h) _ _).extra _
  | again i => exact (h _).extra _
  | outer _ x => exact (x _ a h).extra _
  | loop n i _ _ x y =>
    exact (descend_written (fun j => x (push r j) vacant vacant_written)
      (fun k j t ht => y (push (push r j) k) t ht) _ _).extra _

theorem make_written (p : Pattern Unit) (n : ℕ) : Written (make p n) :=
  written p _ _ vacant_written

end SU8.Generator
