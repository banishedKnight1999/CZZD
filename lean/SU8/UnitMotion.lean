import SU8.PathEnds
import SU8.QuaternionMotion

/-! A local gate follows its own projected coordinates. The
same construction handles all local factors and both final angles. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
structure Local (p d : ℕ) (A B : SquareOp ι) (s : Bool) where
  curve : Path ι
  ends : Follows curve A B s
  speed : Speed p d curve
  regular : Traceless curve

variable {U V : SquareOp ι} {W Z : SquareOp κ} {s t : Bool}

def Local.fixed (p : ℕ) (h : Un U) : Local p 0 U U false where
  curve := Path.constant U h
  ends := ⟨by simp [Path.constant,flag],rfl⟩
  speed := by intro t;simp [Path.constant,F]
  regular := by intro t;simp [Path.body,Path.constant]

def Local.kron (a : Local p d U V s) (b : Local p e W Z t) :
    Local p (d+e) (U ⊗ₖ W) (V ⊗ₖ Z) (s ^^ t) :=
  ⟨a.curve.kron b.curve,a.ends.kron b.ends,a.speed.kron b.speed a.regular,
    a.regular.kron b.regular⟩

def Lift.curve (l : Lift d) (p : ℕ) (x : Sphere d) : Path B where
  atTime t := Q (l.put (route p x t).val)
  rate t := Q (l.put (tangent p x t))
  der t := Q_der (a:=fun s => l.put (route p x s).val) (l.der (route_der p x t))
  unit t := Q_unit ((l.squares _).trans (route p x t).property)

def Lift.localMove (l : Lift d) (p : ℕ) (x : Sphere d) :
    Local p d (Q (l.put x.val)) (Q (l.put (decodePoint (digits p x)).val)) (negative x) where
  curve := l.curve p x
  ends := by
    constructor
    · simp only [Lift.curve,start]
      by_cases h : x.val 0 < 0
      · simp [orient,negative,h,l.neg,Q_neg,flag]
      simp [orient,negative,h,flag]
    simp only [Lift.curve,finish]
  speed t := by
    simp only [Lift.curve,Q_norm,l.squares,B,Fintype.card_fin,Nat.cast_ofNat]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (tangent_bound p x t) (by norm_num)
  regular t := by
    simp only [Path.body,Lift.curve,Q_trace,l.dot,tangent_perp,mul_zero,Complex.ofReal_zero]

end SU8.Rounding
