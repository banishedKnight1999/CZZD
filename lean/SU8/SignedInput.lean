import SU8.CodeWord

/-! Apply the sign bit to the first input gate. Undo the stored
phase shift at the output to restore the positive fixed angle. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
def opposite (q : Full) : Full :=
  ⟨(-q.val.1,-q.val.2),by simpa using q.property⟩

def switch (g : QIS63) := {g with in1 := opposite g.in1}

theorem opposite_frame (q : Full) : frame (opposite q) = -frame q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame,spin,opposite]

theorem switch_K (g : QIS63) : K (switch g) 0 = -K g 0 := by
  change tensor (frame (opposite g.in1)) _ _ = _
  rw [opposite_frame]
  ext i j
  simp [tensor,K,switch]

theorem switch_prefix (g : QIS63) : prefix5 (switch g) = -prefix5 g := by
  unfold prefix5
  rw [switch_K,Matrix.mul_neg]
  rfl

theorem switch_decode (g : QIS63) : decode (switch g) = -decode g := by
  rw [compensated_table,compensated_table,switch_prefix,Matrix.mul_neg]
  rfl

def nativeParameters (w : Code p) : QIS63 :=
  let x := table w.2
  restore (if w.1 then switch x else x)

theorem physical_output (w : Code p) : physical (nativeParameters w) = signedTable w := by
  unfold nativeParameters
  simp only [physical_restore,signedTable]
  split
  · exact switch_decode _
  rfl

def nativePoint (w : Code p) := fields.symm (nativeParameters w)

theorem native_output (w : Code p) : matrix8 (nativePoint w) = output w := by
  rw [matrix8,nativePoint,Equiv.apply_symm_apply,physical_output,output]

end SU8.Rounding
