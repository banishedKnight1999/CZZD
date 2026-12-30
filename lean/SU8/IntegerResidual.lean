import SU8.IntegerDecode

/-! Subtract the rounded input from the decoded word after
clearing both denominators. The equality holds entry by entry for
arbitrary rational input matrices. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Encoding
open SU8.Proxy (G emb)
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.IntegerVerifier
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {p n m j k : ℕ} {α β : Type}
open SU8.Reply SU8.Budget
variable (R : Input) (w : Code p)

def unitGrid (p : ℕ) : ℤ := 2^(p+44)
def unitBound (p : ℕ) : ℤ := 2^(p+17)
def denomBoth := (integerGate w).den * unitGrid p
def residual (i l : Fin 8) :=
  (unitGrid p:G) * (integerGate w).num i l - ((integerGate w).den:G) * saved p R i l

theorem grid_real (p : ℕ) : (unitGrid p:ℝ) = grid p := by simp [unitGrid,grid]
theorem scale_real (p : ℕ) : (unitBound p:ℝ) = scale p := by simp [unitBound,scale]

theorem both_pos : 0 < denomBoth w :=
  mul_pos (integer_spec w).pos (by unfold unitGrid;positivity)

theorem saved_scaled (p : ℕ) (i l : Fin 8) :
    emb (saved p R i l) = (unitGrid p:ℂ) * inputGrid p (asMatrix R) i l := by
  change emb (packG _ _) = _
  apply packG_eq <;> simp only [saved,PaperInput.read_eq,asMatrix,inputGrid,of_apply,grid_real] <;>
    rw [mul_div_cancel₀ _ (grid_pos p).ne']

theorem residual_scaled (i l : Fin 8) :
    emb (residual R w i l) = (denomBoth w:ℂ) *
      (output w - inputGrid p (asMatrix R)) i l := by
  have e : emb ((integerGate w).num i l) = ((integerGate w).den:ℂ)*output w i l :=
    congrArg (fun A : Mat8 => A i l) (integer_spec w).scaled
  rw [residual,map_sub,map_mul,map_mul,map_intCast,map_intCast,saved_scaled,e,
    denomBoth,Int.cast_mul,Matrix.sub_apply]
  ring

theorem square_entry (i l : Fin 8) :
    ((residual R w i l).norm:ℝ) =
      (denomBoth w:ℝ)^2 * ‖(output w-inputGrid p (asMatrix R)) i l‖^2 := by
  rw [GaussianInt.intCast_real_norm,Complex.normSq_eq_norm_sq,residual_scaled,
    norm_mul,mul_pow,Complex.norm_intCast,abs_of_pos (by exact_mod_cast both_pos w)]

end SU8.IntegerVerifier
