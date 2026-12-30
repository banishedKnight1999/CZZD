import SU8.BundleJoin

/-! Combine local gates with active edges in a single squared-speed
bound, then integrate once for that entire time step. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
def travelLength (p d : ℕ) := Real.sqrt (8 * d / denom p ^ 2)

theorem step_size (p d : ℕ) :
    Real.sqrt ((Fintype.card T:ℝ) * d / denom p ^ 2) = travelLength p d := by
  norm_num [travelLength,T,P,B]

variable {a b c : ℕ} {X X' Y₁ Y₁' Z Z' : M} {s r u v : Bool}
  {E E' : Gate} {l : List (T ≃ T)}

theorem start_row (x : Local p a X X' s) (y : Local p b Y₁ Y₁' r)
    (z : Local p c Z Z' u) :
    Close (travelLength p (a+(b+c))) (tensor X Y₁ Z) (tensor X' Y₁' Z') (s ^^ (r ^^ u)) := by
  let m := x.kron (y.kron z)
  rw [← step_size]
  exact m.ends.close m.speed

theorem one_row (x : Local p a X X' s) (y : Local p b Y₁ Y₁' r)
    (z : Local p c Z Z' u) (w : Bundle p d E E' v l) (h : ∀ j ∈ l, supported j) :
    Close (travelLength p (a+(b+c)+d)) (tensor X Y₁ Z * E) (tensor X' Y₁' Z' * E')
      ((s ^^ (r ^^ u)) ^^ v) := by
  let m := x.kron (y.kron z)
  rw [← step_size]
  apply (m.ends.mul w.ends).close
  apply m.speed.mul w.speed
  intro t
  apply w.span
  intro j hj
  change (((x.curve.kron (y.curve.kron z.curve)).body t)ᴴ * mask j).trace = 0
  rw [body_locals]
  exact singles_orth _ _ _ (h j hj)

def identityPath (p : ℕ) : Local p 0 (1:M) 1 false := Local.fixed p (by simp [Un])
def middlePath (p : ℕ) : Local p 0 middleG middleG false := Local.fixed p (unit_of_SU fixedG_su)

theorem support12 : ∀ j ∈ [e23,e12], supported j := by simp [supported]
theorem support13 : ∀ j ∈ [e23,e13], supported j := by simp [supported]
theorem support3 : ∀ j ∈ [e23,e13,e12], supported j := by simp [supported]

end SU8.Rounding
