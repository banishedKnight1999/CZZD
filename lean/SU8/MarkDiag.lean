import SU8.Cartan
import SU8.AxisTheorem
import SU8.CenterBridge

/-! The compressed exterior action in the computational and signed Bell frames.
All three Bell-frame coefficients are evaluated on the circles themselves. -/
noncomputable section
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Cartan SU8.CenterBridge SU8.Word
open scoped Kronecker ComplexConjugate
namespace SU8.MarkCartan

abbrev R3 := Matrix (Fin 3) (Fin 3) ℝ
def lift3 : R3 →+* M3 := Complex.ofRealHom.mapMatrix

def gen (i : Fin 3) : Pair :=
  Complex.I • (pauliY ⊗ₖ (pauliY * AxisTheorem.pauli i))

def pc (X : Pair) : M3 :=
  fun i j => (1/4 : ℂ) * trace ((gen j)ᴴ * Xᵀ * gen i * X)

theorem gen_run (i : Fin 3) : pairGate (AxisTheorem.generators i) = gen i := by
  have e (A B' : Single) : pairGate (AxisTheorem.tensor A B') = A ⊗ₖ B' := by
    ext a b
    simp [pairGate,AxisTheorem.tensor,idx,kroneckerMap_apply]
  have es (X : M4) : pairGate (Complex.I • X) = Complex.I • pairGate X := rfl
  have em (X Y : M4) : pairGate (X * Y) = pairGate X * pairGate Y := by
    rw [pairGate,pairGate,pairGate,submatrix_mul_equiv]
  rw [AxisTheorem.generators,es,em,e,e,← mul_kronecker_mul,mul_one]
  rfl

theorem N_pair (X : M4) : N AxisTheorem.generators X = pc (pairGate X) := by
  have ht (A : M4) : trace A = trace (pairGate A) := by
    simp only [trace,diag_apply,pairGate,submatrix_apply]
    exact (Equiv.sum_comp idx (fun i => A i i)).symm
  ext i j
  rw [N,pc,← gen_run,← gen_run,ht]
  simp only [pairGate,conjTranspose_submatrix,transpose_submatrix,submatrix_mul_equiv]

theorem pc_adj (X : Pair) : pc Xᴴ = (pc X)ᴴ := by
  ext i j
  rw [conjTranspose_apply]
  unfold pc
  rw [StarMul.star_mul, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose,
    show (Xᵀ)ᴴ = (Xᴴ)ᵀ by rfl]
  rw [show star (1 / 4 : ℂ) = 1 / 4 by norm_num,
    trace_mul_comm Xᴴ, Matrix.mul_assoc (gen j)ᴴ]
  exact mul_comm _ _

def bellGen : Fin 3 → M4 :=
  ![!![0,1,0,0;-1,0,0,0;0,0,0,1;0,0,-1,0],
    !![0,0,1,0;0,0,0,-1;-1,0,0,0;0,1,0,0],
    !![0,0,0,1;0,0,1,0;0,-1,0,0;-1,0,0,0]]

set_option maxHeartbeats 5000000 in
theorem base_generators (i : Fin 3) : baseᵀ * gen i = bellGen i * baseᴴ := by
  ext j ⟨a,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_four,
      base,gen,bellGen,pauliY,AxisTheorem.pauli,kroneckerMap_apply,Complex.star_def,
      quad2,quad3,Complex.I_mul_I,Complex.I_sq]

theorem magic_generators (i : Fin 3) : magicᵀ * gen i * magic = bellGen i := by
  have e : magicᵀ * gen i = bellGen i * magicᴴ := by
    simp only [magic,transpose_smul,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      Matrix.smul_mul,Matrix.mul_smul,base_generators]
  rw [e,Matrix.mul_assoc,magic_gram,mul_one]

end SU8.MarkCartan
