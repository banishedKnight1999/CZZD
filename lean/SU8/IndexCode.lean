import SU8.IndexBudget

/-! Finite arithmetic expressions for public indices. The charge includes the
operands and result of each instruction. A power of two writes its full binary
expansion. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
inductive Arith
  | plus | minus | times | div | rem | exponent | logarithm

def Arith.val (x y : ℕ) : Arith → ℕ
  | .plus => x+y
  | .minus => x-y
  | .times => x*y
  | .div => x/y
  | .rem => x%y
  | .exponent => 2^x
  | .logarithm => Nat.log 2 x

def volume (o : Arith) (x y : ℕ) := width x + width y + width (o.val x y) + 1

def Arith.cost (x y : ℕ) (o : Arith) :=
  let b := volume o x y
  match o with
  | .plus | .minus | .exponent => 64*b
  | _ => 256*b*b

inductive Ix (K : Type)
  | lit (value : ℕ)
  | reg (key : K)
  | bin (o : Arith) (x y : Ix K)

def Ix.eval (r : K → ℕ) : Ix K → ℕ
  | .lit x => x
  | .reg p => r p
  | .bin o x y => o.val (x.eval r) (y.eval r)

def Ix.cost (r : K → ℕ) : Ix K → ℕ
  | .lit x => width x + 1
  | .reg p => width (r p) + 1
  | .bin o x y => x.cost r + y.cost r + o.cost (x.eval r) (y.eval r)

theorem Ix.output (r : K → ℕ) (e : Ix K) : width (e.eval r) ≤ e.cost r := by
  cases e with
  | lit | reg => simp [eval,cost]
  | bin o x y =>
    rw [eval,cost]
    apply le_trans _ (Nat.le_add_left _ _)
    have h : width (o.val (x.eval r) (y.eval r)) ≤ volume o (x.eval r) (y.eval r) :=
      by unfold volume;omega
    generalize volume o (x.eval r) (y.eval r) = b at h
    cases o <;> simp only [Arith.cost] <;> unfold volume at * <;> nlinarith

structure Num (s : World) (a : Amount s) : Prop where
  code : ∃ x : Ix s.Key, (∀ i, x.eval (s.env i) = a i) ∧ Cheap s (fun i => x.cost (s.env i))

theorem Num.bits (h : Num s a) : Cheap s (fun i => width (a i)) := by
  obtain ⟨x,v,w⟩ := h.code
  exact w.weaken (fun i => by rw [← v];exact Ix.output _ _)

theorem Num.lit (s : World) (x : ℕ) : Num s (fun _ => x) :=
  ⟨.lit x,fun _ => rfl,Cheap.lit s _⟩

theorem Num.read (p : s.Key) (h : Cheap s (fun i => width (s.env i p))) :
    Num s (fun i => s.env i p) :=
  ⟨.reg p,fun _ => rfl,h.add (Cheap.lit s 1)⟩

end SU8.Generator
