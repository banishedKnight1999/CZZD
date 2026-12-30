import SU8.CorrectedInput

/-! Errors pass unchanged through the surrounding unitary
blocks. The difference of the two controlled gates has one nonzero block. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open Matrix SU8.Fiber SU8.CenterBridge SU8.Word SU8.Reconstruct SU8.ExteriorPhase
open scoped Kronecker
open SU8.RegularShift SU8.CompiledCartan SU8.Cartan SU8.RightAlignment SU8.Encoding

open SU8.Rotation SU8.PhysicalAudit

theorem phase_invariance (p : Circle) (X : Pair) :
    Encoding.F (p.val • X) = Encoding.F X := by
  rw [F_trace,F_trace,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,conj_unit,one_smul]

theorem block_error (d : Samples) :
    Encoding.F (revisedBlock d-pairGate (B0 d)) =
      Encoding.F (newQ2 d-pairGate (Q2 d)) := by
  rw [revisedBlock,(Q2_ok d).2,pair_scale,← smul_sub,phase_invariance]

theorem controlled_error (X Y Z : Pair) :
    Encoding.F (ctrl X Z - ctrl Y Z) = Encoding.F (X-Y) := by
  have a : ctrl X Z - ctrl Y Z = pzero ⊗ₖ (X-Y) := by
    rw [ctrl,ctrl,add_sub_add_right_eq_sub]
    ext i j
    simp [kroneckerMap_apply,mul_sub]
  have t : Encoding.F pzero = 1 := by
    simp [Encoding.F,pzero,Word.B,Fin.sum_univ_two]
  rw [a,F_tensor,t,one_mul]

theorem front_unitary (q : Full) : Un (front (frame q)) :=
  unitTensor (Sectors.un_of_su (Sectors.su_frame q)) (by rw [Un,conjTranspose_one,Matrix.one_mul])

theorem output_unitary (d : Samples) :
    Un (ctrl (pairGate (A0 d)) (pairGate (A1 d))) := by
  have t : Un (diag2 (A0 d) (A1 d)) := diag_unitary.mpr ⟨(A0_spectrum d).1,A1_unit d⟩
  rw [← diag_ctrl,Un,toGate,conjTranspose_submatrix,submatrix_mul_equiv,
    show (diag2 (A0 d) (A1 d))ᴴ*diag2 (A0 d) (A1 d)=1 from t,submatrix_one_equiv]

theorem gate_error (d : Samples) :
    Encoding.F (revisedGate d-sourceGate d) =
      Encoding.F (newQ2 d-pairGate (Q2 d)) := by
  have h := (front_unitary (rotY (finalY d))).mul (output_unitary d)
  have m : Un (decode (centralCode (centerP d) (centerQ d))) := (decode_special _).1
  rw [revisedGate,computed_source,combineBlocks,combineBlocks,← Matrix.sub_mul,
    F_right (front_unitary _),← Matrix.mul_sub,F_left (h.mul m),controlled_error,block_error]

def revisedMatrix (d : Samples) :=
  (revisedGate d).submatrix PhysicalAudit.index.symm PhysicalAudit.index.symm

theorem gate_bound (d : Samples) :
    Encoding.F (revisedMatrix d-target d) < Budget.eta (digits d) / 65536 := by
  have a : (sourceGate d).submatrix PhysicalAudit.index.symm PhysicalAudit.index.symm =
      target d := by
    rw [source_eq];ext i j;simp
  rw [revisedMatrix,← a,norm_index,gate_error]
  linarith [corrected_error d,Budget.eta_pos (digits d)]

end SU8.CompilerRun
