import SU8.PhysicalParameters
import SU8.CenterBridge

/-!
The physical schedule of Theorem 10.1, independent of the recursive
word evaluator. Each ZZ matrix is given on the computational basis;
the fixed positive angle at time six is explicit. The two omitted
interactions do not appear in the matrix product.
-/
open Matrix SU8.Word SU8.Reconstruct SU8.CenterBridge
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.PhysicalAudit

def zzAt (i j : T → B) (a : ℝ) : Gate :=
  diagonal (fun t => Complex.exp ((if i t = j t then (a:ℂ) else -(a:ℂ))*Complex.I))

def E12 (q : Circle) := zzAt (fun t => t.1) (fun t => t.2.1) q.val.arg
def E13 (q : Circle) := zzAt (fun t => t.1) (fun t => t.2.2) q.val.arg
def E23 (q : Circle) := zzAt (fun t => t.2.1) (fun t => t.2.2) q.val.arg
def fixed12 := zzAt (fun t => t.1) (fun t => t.2.1) (Real.pi/4)

theorem phase_eq (q : Circle) : Complex.exp ((q.val.arg:ℂ)*Complex.I) = q.val := by
  have hn : q.val ≠ 0 := norm_ne_zero_iff.mp (by rw [q.property];exact one_ne_zero)
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.cos_arg hn,
    Complex.sin_arg,q.property,div_one,div_one,Complex.re_add_im]

theorem zz_edge (p : T ≃ T) (q : Circle) (a : ℝ)
    (h : Complex.exp ((a:ℂ)*Complex.I) = q.val) :
    zzAt (fun t => (p t).1) (fun t => (p t).2.1) a = eval (edge p q) := by
  rw [zzAt,edge_diag]
  apply congrArg (diagonal (n:=T) (α:=ℂ))
  funext t
  split
  · exact h
  · rw [← h,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,neg_mul,mul_neg]

theorem edge12 (q : Circle) : E12 q = eval (edge e12 q) := zz_edge e12 q _ (phase_eq q)
theorem edge13 (q : Circle) : E13 q = eval (edge e13 q) := zz_edge e13 q _ (phase_eq q)
theorem edge23 (q : Circle) : E23 q = eval (edge e23 q) := zz_edge e23 q _ (phase_eq q)

theorem fixed_angle : fixed12 = eval (edge e12 quarter) := by
  apply zz_edge e12 quarter (Real.pi/4)
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
      Real.cos_pi_div_four,Real.sin_pi_div_four]
  rfl

def Y (q : Circle) : M := !![(q.val.re:ℂ),(q.val.im:ℂ); -(q.val.im:ℂ),(q.val.re:ℂ)]
def middleG : M := quat (1/2) (-1/2) (-1/2) (1/2)
def zeroZ (q : Reduced) := quat q.val.1 q.val.2.im q.val.2.re 0

theorem y_eq (z : Circle) : Y z = frame (rotY z) := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [Y,frame,rotY,spin,Complex.star_def]

theorem z_eq (q : Reduced) : zeroZ q = frame (full q) := by
  simp [zeroZ,quat,frame,full,Complex.re_add_im]

def local8 (x : QIS63) := tensor (Y x.outY * rotZ x.outZ) (frame x.out2) (frame x.out3)

def K (x : QIS63) : Fin 9 → Gate :=
  ![tensor (frame x.in1) (zeroZ (x.v2 0)) (zeroZ (x.v3 0)),
    tensor 1 (zeroZ (x.v2 1)) (zeroZ (x.v3 1)),
    tensor 1 (zeroZ (x.v2 2)) (zeroZ (x.v3 2)),
    tensor middleG (zeroZ (x.v2 3)) (zeroZ (x.v3 3)),
    tensor 1 (zeroZ (x.v2 4)) (zeroZ (x.v3 4)),
    tensor middleG (zeroZ (x.v2 5)) (frame x.mid3),
    tensor 1 (zeroZ (x.v2 6)) (Y x.y6),
    tensor 1 (zeroZ (x.v2 7)) (Y x.y7),
    local8 x]

def prefix5 (x : QIS63) : Gate :=
  K x 5 * (E23 (x.p23 4) * E13 (x.p13 3) * E12 (x.p12 4)) *
  K x 4 * (E23 (x.p23 3) * E13 (x.p13 2) * E12 (x.p12 3)) *
  K x 3 * (E23 (x.p23 2) * E12 (x.p12 2)) *
  K x 2 * (E23 (x.p23 1) * E13 (x.p13 1) * E12 (x.p12 1)) *
  K x 1 * (E23 (x.p23 0) * E13 (x.p13 0) * E12 (x.p12 0)) *
  K x 0

def suffix (x : QIS63) : Gate :=
  (E23 (x.p23 7) * E13 (x.p13 6) * E12 (x.p12 5)) *
  K x 7 * (E23 (x.p23 6) * E13 (x.p13 5)) *
  K x 6 * (E23 (x.p23 5) * E13 (x.p13 4))

/-- The native eight-layer matrix with the positive π/4 coupling.
There is no scalar-phase field and no compensation instruction. -/
def physical (x : QIS63) : Gate := local8 x * suffix x * fixed12 * prefix5 x

theorem all_locals (x : QIS63) (i : Fin 9) :
    eval (localLetter (widen x) i.val) = K x i := by
  have h₀ : spinGate (first (widen x) 0) = frame x.in1 := packet_eval _
  have h₁ : spinGate (first (widen x) 1) = 1 := id_eval
  have h₂ : spinGate (first (widen x) 2) = 1 := id_eval
  have h₃ : spinGate (first (widen x) 3) = middleG := rfl
  have h₄ : spinGate (first (widen x) 4) = 1 := id_eval
  have h₅ : spinGate (first (widen x) 5) = middleG := rfl
  have h₆ : spinGate (first (widen x) 6) = 1 := id_eval
  have h₇ : spinGate (first (widen x) 7) = 1 := id_eval
  have h₈ : spinGate (first (widen x) 8) = Y x.outY * rotZ x.outZ := by
    rw [y_eq,advance_eq];exact packet_eval _
  fin_cases i <;>
    simp [local_split,front_back,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,K,z_eq,y_eq,local8] <;> rfl

end SU8.PhysicalAudit
