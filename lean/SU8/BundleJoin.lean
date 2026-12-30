import SU8.EdgeBundle

/-! The three possible active sets at a time step have two or
three independent couplings. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A A' B B' : Gate} {s r : Bool} {l k : List (T ≃ T)}

def Bundle.join (a : Bundle p d A A' s l) (b : Bundle p e B B' r k)
    (h : ∀ i ∈ l, ∀ j ∈ k, ((mask i)ᴴ * mask j).trace = 0) :
    Bundle p (d+e) (A*B) (A'*B') (s ^^ r) (l++k) where
  curve := a.curve.mul b.curve
  ends := a.ends.mul b.ends
  speed := a.speed.mul b.speed (by
    intro t
    rw [a.rest]
    apply vanish_rev
    apply a.span
    intro i hi
    exact vanish_rev (b.span t _ (h i hi)))
  diag t := (a.diag t).mul (b.diag t)
  vel t := by rw [a.space b];exact (a.vel t).add (b.vel t)
  span t Z f := by
    rw [a.space b,Matrix.mul_add,trace_add,a.span t _ (fun j hj => f j (List.mem_append_left k hj)),
      b.span t _ (fun j hj => f j (List.mem_append_right l hj)),add_zero]

def travel23 (p : ℕ) (x : Circle) : Bundle p 1 (E23 x) (E23 (fCircle p x)) (nCircle x) [e23] := by
  rw [edge23,edge23]
  exact single _ _ _

def travel13 (p : ℕ) (x : Circle) : Bundle p 1 (E13 x) (E13 (fCircle p x)) (nCircle x) [e13] := by
  rw [edge13,edge13]
  exact single _ _ _

def travel12 (p : ℕ) (x : Circle) : Bundle p 1 (E12 x) (E12 (fCircle p x)) (nCircle x) [e12] := by
  rw [edge12,edge12]
  exact single _ _ _

def pair13 (p : ℕ) (x y : Circle) := (travel23 p x).join (travel13 p y) (by simpa using edge_orth.1)

def pair12 (p : ℕ) (x y : Circle) := (travel23 p x).join (travel12 p y) (by simpa using edge_orth.2.1)

def triple (p : ℕ) (x y z : Circle) :=
  (pair13 p x y).join (travel12 p z) (by simpa using edge_orth.2)

end SU8.Rounding
