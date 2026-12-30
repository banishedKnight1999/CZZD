import SU8.FrameMemory
import SU8.MatrixInput

/-! The public sizes occupy the first two locations. The remaining locations contain
the positive numerator, negative numerator and denominator for each real and
imaginary part. -/
open SU8.Net SU8.Board SU8.Program SU8.Reply
namespace SU8.UniformCompiler
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {L p k n : ℕ}
def location : InputKey → ℕ
  | .length => 0
  | .prec => 1
  | .entry i j b s => 2 + i.val*48 + j.val*6 + b.toNat*3 + s.val

def keyAt : ℕ → InputKey
  | 0 => .length
  | 1 => .prec
  | a+2 =>
    .entry ⟨a/48%8,Nat.mod_lt _ (by decide)⟩ ⟨a/6%8,Nat.mod_lt _ (by decide)⟩
      (decide (a/3%2=1)) ⟨a%3,Nat.mod_lt _ (by decide)⟩

theorem keyAt_location (q : InputKey) : keyAt (location q) = q := by
  cases q with
  | length | prec => rfl
  | entry i j b s =>
    rw [location,show 2+i.val*48+j.val*6+b.toNat*3+s.val =
      i.val*48+j.val*6+b.toNat*3+s.val+2 by omega,keyAt]
    congr 1
    · apply Fin.ext;dsimp;cases b <;> simp <;> omega
    · apply Fin.ext;dsimp;cases b <;> simp <;> omega
    · cases b <;> simp <;> omega
    · apply Fin.ext;dsimp;cases b <;> simp <;> omega

def layout : Layout InputKey where
  slots := 386
  index := location
  fits := by
    intro q
    cases q with
    | length | prec => decide
    | entry i j b s => cases b <;> simp [location] <;> omega

end SU8.UniformCompiler
