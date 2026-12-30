import SU8.BalancedBlocks

/-! Eigenvectors of the input Pauli combination give two columns
of the rotated observable. No normalization of a complex spinor
is needed. -/
open Matrix SU8.PolarPolynomial SU8.TransferK SU8.SpinChart SU8.Quartic
noncomputable section
namespace SU8.RotatedBlocks
set_option maxHeartbeats 1100000
set_option maxRecDepth 10500

variable {i g t u z ω κ a b : ℂ} {V Vc : M 8 ℂ} {x : Vec ℂ}

def col (a b : ℂ) := gate a 0 b 0

theorem choose_col (hi : i^2 = -1) (hk : κ^2 = normSq x) (hn : κ ≠ 0) :
    ∃ a b, (a ≠ 0 ∨ b ≠ 0) ∧ tilt i x * col a b = κ • col a b := by
  let p := x 0-x 1*i
  let q := x 0+x 1*i
  have k : x 2^2 + p*q = κ^2 := by
    rw [hk,normSq,Fin.sum_univ_three]
    unfold p q
    linear_combination -(x 1)^2*hi
  have e {a b : ℂ} (ha : x 2*a+p*b = κ*a) (hb : q*a+(-x 2)*b = κ*b) :
      tilt i x * col a b = κ • col a b := by
    change gate (x 2) p q (-x 2) * gate a 0 b 0 = κ • gate a 0 b 0
    rw [gate_mul,ha,hb]
    simp only [gate,fromBlocks_smul,smul_smul,mul_zero,add_zero]
  by_cases hh : x 2+κ = 0
  · refine ⟨p,κ-x 2,Or.inr ?_,e (by ring) ?_⟩
    · intro hz
      exact hn (by linear_combination hh/2+hz/2)
    · linear_combination k
  · exact ⟨x 2+κ,q,Or.inl hh,e (by linear_combination k) (by ring)⟩

def image (V : M 8 ℂ) (t a b : ℂ) := first t * blocks V * col a b

theorem image_eq (V : M 8 ℂ) (t a b : ℂ) :
    image V t a b = fromBlocks (compress (blocks V) 1 t a b) (0 : M 4 ℂ)
      (compress (blocks V) (-t) 1 a b) (0 : M 4 ℂ) := by
  conv_lhs => rw [image,Matrix.mul_assoc,← fromBlocks_toBlocks (blocks V)]
  simp only [first,gate,col,fromBlocks_multiply,smul_mul_assoc,mul_smul_comm,one_mul,
    mul_one,zero_smul,mul_zero,add_zero,smul_zero,compress]

theorem col_eigen (h : Reciprocal V Vc g) (ht : Chart z ω t u)
    (he : tilt i x * col a b = κ • col a b) :
    rotated ω (split z (obs i V Vc x)) * image V t a b =
    (scale ℂ^2*ω*g*κ) • image V t a b := by
  rw [ht.rotate,join_obs,image,smul_mul_assoc,Matrix.mul_assoc _ (lastGate u),
    ← Matrix.mul_assoc (lastGate u) _ _,← Matrix.mul_assoc (lastGate u) _ _,ht.gates.2,
    smul_mul_assoc,one_mul,smul_mul_assoc,mul_smul_comm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (blocks Vc)ᵀ,h.left,smul_mul_assoc,one_mul,mul_smul_comm,he,
    mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_smul_comm]
  module

theorem eigen_blocks {H J K G : M 4 ℂ} {μ : ℂ}
    (h : fromBlocks H J K G * image V t a b = μ • image V t a b) :
    let A := compress (blocks V) 1 t a b
    let C := compress (blocks V) (-t) 1 a b
    H*A+J*C = μ • A ∧ K*A+G*C = μ • C := by
  rw [image_eq,fromBlocks_multiply,fromBlocks_smul,fromBlocks_inj] at h
  exact ⟨h.1,h.2.2.1⟩

end SU8.RotatedBlocks
