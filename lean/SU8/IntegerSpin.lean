import SU8.IntegerPieces

/-! Clear denominators in SU(2) blocks and diagonal phases.
Conjugation changes only the imaginary integer. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Encoding
open SU8.Proxy (G emb)
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.IntegerVerifier
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {p n m j k : ℕ} {α β : Type}
def packG (a b : ℤ) : G := ⟨a,b⟩

def spinG (d : ℤ) (a b : G) : Piece B := ⟨!![a,b;-star b,star a],d⟩

def phasesG (d : ℤ) (z : G) (c : α → Prop) [DecidablePred c] [DecidableEq α] :
    Piece α := ⟨diagonal (fun i => if c i then z else star z),d⟩

variable {x y d : ℤ} {u v : ℝ} {a b : G} {z w : ℂ}

theorem packG_eq (h : (x:ℝ) = d*u) (g : (y:ℝ) = d*v) :
    emb (packG x y) = (d:ℂ) * (⟨u,v⟩:ℂ) := by
  apply Complex.ext <;>
    simp [emb,GaussianInt.toComplex_def₂,packG,Complex.mul_re,Complex.mul_im,h,g]

theorem star_scaled (h : emb a = (d:ℂ)*z) : emb (star a) = (d:ℂ)*star z := by
  rw [GaussianInt.toComplex_star,h,map_mul,map_intCast];rfl

theorem spinG_eq (h : emb a = (d:ℂ)*z) (g : emb b = (d:ℂ)*w) :
    emb.mapMatrix (spinG d a b).num = (d:ℂ) • spin z w := by
  ext i l
  fin_cases i <;> fin_cases l
  · exact h
  · exact g
  · change emb (-star b) = (d:ℂ) * (-star w)
    rw [map_neg,star_scaled g,mul_neg]
  exact star_scaled h

theorem phasesG_eq [Fintype α] [DecidableEq α] (c : α → Prop) [DecidablePred c]
    (h : emb a = (d:ℂ)*z) :
    emb.mapMatrix (phasesG d a c).num =
      (d:ℂ) • diagonal (fun i => if c i then z else star z) := by
  ext i l
  by_cases e : i=l
  · subst l
    simp only [phasesG,RingHom.mapMatrix_apply,map_apply,Matrix.smul_apply,smul_eq_mul,
      diagonal_apply_eq]
    split
    · exact h
    exact star_scaled h
  simp only [phasesG,RingHom.mapMatrix_apply,map_apply,Matrix.smul_apply,
    diagonal_apply_ne _ e,map_zero,smul_zero]

end SU8.IntegerVerifier
