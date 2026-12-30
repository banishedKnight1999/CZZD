import SU8.CurveQuartics

/-! The two Gaussian evaluations are an adjoint pair after
transposition. The scalar relating the first to the actual unitary
is a positive real power of the common integer denominator. -/
open Matrix SU8.ProxySymbols SU8.ExactTables SU8.ProxyProgram SU8.TransferK
open SU8.Reply SU8.SpinChart SU8.FixedProxy
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.ComplexTables
set_option maxHeartbeats 1200000
set_option maxRecDepth 12500
set_option exponentiation.threshold 1100

variable {v : ExactTables.Vector} {U V : Proxy.M 7} {D : ℝ} {p : ℕ} {R : Input}

theorem variable_at (v : ExactTables.Vector) (j : Index) :
    hom v (vars j) = (v j:ℂ) := by
  rw [hom,RingHom.comp_apply,vars,applyAt,MvPolynomial.eval_X]
  exact map_intCast castZ _ |>.trans (by simp)

theorem adjoint (v : ExactTables.Vector) :
    (blocks (negative v))ᵀ = (blocks (positive v))ᴴ := by
  ext i j
  simp only [negative,positive,ProxySymbols.sample,blocks,transpose_apply,submatrix_apply,
    conjTranspose_apply,variable_at,Complex.star_def,map_pow,map_intCast,map_mul,map_add,
    Complex.conj_I]

def magnitude (p : ℕ) (R : Input) := (den p (saved p R):ℝ)^1008

structure Normal (v : ExactTables.Vector) (V : Proxy.M 7) (D : ℝ) : Prop where
  pos : 0 < D
  full : Fiber.Un (blocks V)
  scaled : positive v = (D:ℂ) • V

theorem Normal.blocks_pos (h : Normal v V D) :
    blocks (positive v) = (D:ℂ) • blocks V := by rw [h.scaled];rfl

theorem Normal.blocks_neg (h : Normal v V D) :
    (blocks (negative v))ᵀ = (D:ℂ) • (blocks V)ᴴ := by
  rw [adjoint,h.blocks_pos,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal]

theorem Normal.reciprocal (h : Normal v V D) :
    Reciprocal (positive v) (negative v) ((D:ℂ)^2) := by
  have e : (blocks V)ᴴ * blocks V = 1 := h.full
  constructor <;> rw [h.blocks_pos,h.blocks_neg,smul_mul_assoc,mul_smul_comm,smul_smul,sq]
  · rw [e]
  · rw [Matrix.mul_eq_one_comm.mp e]

theorem Normal.nz (h : Normal v V D) : (D:ℂ)^2 ≠ 0 :=
  pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h.pos.ne')

theorem scaled_num (p : ℕ) (R : Input) :
    positive (vector p R) =
      (den p (saved p R):ℂ)^1007 • Proxy.emb.mapMatrix (num p (saved p R)) := by
  ext i j
  simp only [positive,ProxySymbols.sample,variable_at,vector,Matrix.smul_apply,smul_eq_mul,
    RingHom.mapMatrix_apply,Matrix.map_apply,Proxy.emb,GaussianInt.toComplex_def]
  rw [mul_comm Complex.I]

theorem normalized (hu : certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    Normal (vector p R) (ProxyProgram.V p R) (magnitude p R) := by
  obtain ⟨r,_,_⟩ := certified_proxy hu h
  refine ⟨pow_pos (by exact_mod_cast r.2.2.1) _,TransferK.unitary r.1.1,?_⟩
  rw [scaled_num,r.2.2.2.2.1,smul_smul,magnitude,Complex.ofReal_pow,Complex.ofReal_intCast,
    ← pow_succ]
  rfl

end SU8.ComplexTables
