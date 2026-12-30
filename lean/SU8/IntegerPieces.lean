import SU8.CodeCheck
import SU8.Reply

/-! All entries of one matrix share an integer denominator.
The indices count stereographic points and fixed half-integer gates. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Encoding
open SU8.Proxy (G emb)
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.IntegerVerifier
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {p n m j k : ℕ} {α β : Type}
structure Piece (α : Type) where
  num : Matrix α α G
  den : ℤ

structure Spec [Fintype α] [DecidableEq α] (p n k : ℕ) (x : Piece α) (A : Matrix α α ℂ) : Prop where
  pos : 0 < x.den
  limit : x.den ≤ (4*radius p^2)^n * 2^k
  scaled : emb.mapMatrix x.num = (x.den:ℂ) • A

variable {x y : Piece α} {z : Piece β}
variable {A B' : Matrix α α ℂ} {C : Matrix β β ℂ}

def Piece.kron (x : Piece α) (y : Piece β) : Piece (α × β) := ⟨x.num ⊗ₖ y.num,x.den*y.den⟩
def Piece.mul [Fintype α] (x y : Piece α) : Piece α := ⟨x.num*y.num,x.den*y.den⟩
def Piece.change (x : Piece α) (s : Bool) : Piece α :=
  ⟨if s then -x.num else x.num,x.den⟩

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem Spec.both (a : Spec p n k x A) (b : Spec p m j z C) :
    x.den*z.den ≤ (4*radius p^2)^(n+m)*2^(k+j) := by
  rw [pow_add,pow_add,mul_mul_mul_comm]
  exact mul_le_mul a.limit b.limit b.pos.le (a.pos.le.trans a.limit)

theorem Spec.mul (a : Spec p n k x A) (b : Spec p m j y B') :
    Spec p (n+m) (k+j) (x.mul y) (A*B') := by
  refine ⟨mul_pos a.pos b.pos,a.both b,?_⟩
  simp only [Piece.mul,map_mul,a.scaled,b.scaled,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Int.cast_mul,mul_comm (y.den:ℂ) (x.den:ℂ)]

theorem Spec.kron (a : Spec p n k x A) (b : Spec p m j z C) :
    Spec p (n+m) (k+j) (x.kron z) (A ⊗ₖ C) := by
  refine ⟨mul_pos a.pos b.pos,a.both b,?_⟩
  have e : emb.mapMatrix (x.num ⊗ₖ z.num) =
      emb.mapMatrix x.num ⊗ₖ emb.mapMatrix z.num := by
    ext i l
    simp only [RingHom.mapMatrix_apply,map_apply,kroneckerMap_apply,map_mul]
  simp only [Piece.kron,e,a.scaled,b.scaled,smul_kronecker,kronecker_smul,
    smul_smul,Int.cast_mul,mul_comm (z.den:ℂ) (x.den:ℂ)]

theorem Spec.change (a : Spec p n k x A) (s : Bool) :
    Spec p n k (x.change s) (if s then -A else A) := by
  refine ⟨a.pos,a.limit,?_⟩
  cases s <;> simp only [Piece.change,Bool.false_eq_true,↓reduceIte,map_neg,a.scaled,smul_neg]

end SU8.IntegerVerifier
