import SU8.PolarFactors
import SU8.ScaledGram

/-! Evaluation at a specified radical and separation into the
even and odd terms of the second square root. -/
open Matrix SU8.PolarPolynomial SU8.SpinChart SU8.ScaledGram SU8.Radical
noncomputable section
namespace SU8.PolarFactors
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

variable {R : Type} [CommRing R] {q ρ ω W : R}

theorem eval_marker (hr : ρ^2 = q) (W : R) (U V : Family R) (A B D E : M 4 R) :
    (marker W q U V A B D E).a + ρ*(marker W q U V A B D E).b =
    reduced W U V (D+ρ • A) (E+ρ • B) := by
  let φ : Pair q →+* R := lift (RingHom.id R) ρ hr
  have hc (a : R) : φ (base q a) = a := by simp [φ]
  have he : φ (root q) = ρ := by simp [φ]
  have hm (X : M 4 R) : φ.mapMatrix ((base q).mapMatrix X) = X := by
    ext i j;exact hc _
  have hf (F : Family R) : family φ (family (base q) F) = F := funext fun j => hm (F j)
  have ha (X Y : M 4 R) : φ.mapMatrix (affine q X Y) = X + ρ • Y := by
    rw [affine,map_add,smul_map,hm,hm,he]
  change φ (marker W q U V A B D E) = _
  rw [marker,reduced_map,hc,hf,hf,ha,ha]

theorem L_parts (hw : ω^2 = W) (s r : R) (A B : M 4 R) :
    L (component ω A B) (component (-ω) A B) s r =
    component ω (polar₀ W s A B (gram₀ W A B) (gram₁ A B) + r • A)
      (polar₁ s A B (gram₀ W A B) (gram₁ A B) + r • B) := by
  rw [L,product A B hw,← hw]
  simp only [component,polar₀,polar₁,Matrix.mul_sub,Matrix.mul_add,Matrix.add_mul,
    mul_smul_comm,smul_mul_assoc,mul_one]
  module

theorem wedge_parts (hw : ω^2 = W) (U V : Family R) (T P : M 4 R) :
    wedge U V (component ω T P) (component ω T P) =
    scale R ^ 2 • ((wedge U V T T + W • wedge U V P P) +
      ω • (wedge U V T P + wedge U V P T)) := by
  ext i j
  simp only [wedge,component,transpose_smul,transpose_add,Matrix.mul_add,Matrix.add_mul,
    mul_smul_comm,smul_mul_assoc,trace_smul,trace_add,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,← hw]
  ring

def symAt (a : R) (A B : M 3 R) :=
  a • ((A*B-B*A)+(A*B-B*A)ᵀ)

theorem comm_parts {a : R} (h : a*2 = 1) (ω : R) (X Y : M 3 R) :
    (symAt a (scale R ^ 2 • (X + ω • Y)) (scale R ^ 2 • (X + (-ω) • Y))).det =
      (ω*scale R^4)^3 * score X Y := by
  have e : scale R ^ 2 • (X + ω • Y) * scale R ^ 2 • (X + (-ω) • Y) -
      scale R ^ 2 • (X + (-ω) • Y) * scale R ^ 2 • (X + ω • Y) =
      (2*(ω*scale R^4)) • (Y*X-X*Y) := by
    simp only [smul_mul_assoc,mul_smul_comm,Matrix.add_mul,Matrix.mul_add]
    module
  rw [symAt,e,transpose_smul,← smul_add,smul_smul,← mul_assoc a,h,one_mul,det_smul,
    Fintype.card_fin,score]

theorem determinant {a : R} (h : a*2 = 1) (hw : ω^2 = W) (U V : Family R)
    (T P : M 4 R) :
    let M₁ := component ω T P
    let M₂ := component (-ω) T P
    (symAt a (wedge U V M₁ M₁) (wedge U V M₂ M₂)).det =
    (ω*scale R^4)^3 * reduced W U V T P := by
  dsimp only
  rw [wedge_parts hw,wedge_parts (show (-ω)^2 = W by rw [neg_sq,hw]),comm_parts h,reduced]

end SU8.PolarFactors
