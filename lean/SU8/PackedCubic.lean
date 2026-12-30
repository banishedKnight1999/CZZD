import SU8.CubicNorm
import SU8.PackedValues
import SU8.SpinChart

/-! Verify the cubic and its leading inverse on the fixed residue
class. Its four coefficients are checked by specializing c to
0, 1, 2 and 3 while retaining all z coefficients. -/
open SU8.PackedLane SU8.ResidueData SU8.Residue SU8.CubicRing
open SU8.FixedProxy SU8.SpinChart SU8.PolarPolynomial
noncomputable section
namespace SU8.PackedCubic
set_option exponentiation.threshold 1100
set_option maxHeartbeats 4800000
set_option maxRecDepth 48000

abbrev D := PackedLane.Word
def b₀ := word B0 (by decide)
def b₁ := word [500,514,584,819,979] (by decide)
def b₂ := word [985,823,238,438,996,53] (by decide)
def b₃ := word Lam (by decide)

def coefficients : ℕ → D
  | 0 => b₀
  | 1 => b₁
  | 2 => b₂
  | _ => b₃

def inverse : D :=
  let a := b₃ ^ 7
  let b := a ^ 3
  let c := b ^ 3
  let d := c ^ 2
  let e := d ^ 2
  let f := e ^ 2
  694*f^2

theorem inverse_ok : b₃ * inverse = 1 := by
  apply PackedLane.Word.ext
  decide +kernel

def relation := inverseVector coefficients inverse
abbrev R := Elem relation

theorem lawful : Law coefficients relation :=
  normalized coefficients inverse inverse_ok

def plus : Signals K := signals 469 X₀ Y₀
def minus : Signals K := signals (-469) Y₀ X₀

def sample (v : D) :=
  let a := (system variableZ v 469 (change inject plus)).b
  let b := (system variableZ v (-469) (change inject minus)).b
  a+b

def target (v : D) : D := 2*(b₀+b₁*v+b₂*v^2+b₃*v^3)

theorem test0 : sample 0 = target 0 := by apply PackedLane.Word.ext;decide +kernel
theorem test1 : sample 1 = target 1 := by apply PackedLane.Word.ext;decide +kernel
theorem test2 : sample 2 = target 2 := by apply PackedLane.Word.ext;decide +kernel
theorem test3 : sample 3 = target 3 := by apply PackedLane.Word.ext;decide +kernel

def includeK : K →+* R := (emb relation).comp inject
def z : R := emb relation variableZ
def c : R := gen relation

def left := system z c 469 (change includeK plus)
def right := system z c (-469) (change includeK minus)

end SU8.PackedCubic
