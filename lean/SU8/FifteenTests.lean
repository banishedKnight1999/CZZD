import SU8.ShiftPowers

/-! Three doubled angles and the sine and cosine of all
pairwise sums and differences account for the fifteen tests. -/
open SU8.Reconstruct SU8.SignTable SU8.CompilerRun SU8.Circuit SU8.CompiledCartan
open scoped ComplexConjugate
noncomputable section
namespace SU8.RegularShift
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {δ : ℝ} {i j : Fin 16}
def power (a : Circle) (n : ℕ) : Circle :=
  ⟨a.val^n,by rw [norm_pow,a.property,one_pow]⟩

def frequency (j : Fin 3) := 2^j.val

def advanceTriple (z : Triple) (w : Circle) : Triple :=
  fun j => Reconstruct.times (z j) (power w (frequency j))

def low : Fin 3 → Fin 3 := ![0,0,1]
def high : Fin 3 → Fin 3 := ![1,2,2]

abbrev Check := Fin 3 ⊕ (Fin 3 × Bool × Bool)

def combine (a b : Circle) (minus : Bool) :=
  if minus then quotient a b else Reconstruct.times a b

def component (u : Circle) (cosine : Bool) :=
  if cosine then Reconstruct.times imaginary u else u

def factor (z : Triple) : Check → Circle
  | .inl j => power (z j) 2
  | .inr (j,b,c) => component (combine (z (low j)) (z (high j)) b) c

def rate : Check → ℕ
  | .inl j => frequency j * 2
  | .inr (j,b,_) =>
    if b then frequency (high j) - frequency (low j)
    else frequency (high j) + frequency (low j)

theorem rate_bounds (k : Check) : 1 ≤ rate k ∧ rate k ≤ 8 := by
  rcases k with j|⟨j,b,c⟩
  · fin_cases j <;> decide
  cases b <;> cases c <;> fin_cases j <;> decide

theorem quotient_power (u : Circle) {m n : ℕ} (e : m ≤ n) :
    u.val ^ n * conj (u.val ^ m) = u.val ^ (n-m) := by
  conv_lhs => rw [← Nat.sub_add_cancel e,pow_add]
  rw [mul_assoc,mul_comm _ (conj _),← show (power u m).val = u.val^m from rfl,conj_unit,mul_one]

theorem advance_eq (z : Triple) (w : Circle) (k : Check) :
    (factor (advanceTriple z w) k).val = (factor z k).val * w.val^(rate k) := by
  rcases k with j|⟨j,b,c⟩
  · simp only [factor,advanceTriple,power,Reconstruct.times,rate,pow_mul,mul_pow]
  have e : frequency (low j) ≤ frequency (high j) := by fin_cases j <;> decide
  have t : (combine (advanceTriple z w (low j)) (advanceTriple z w (high j)) b).val =
      (combine (z (low j)) (z (high j)) b).val *
        w.val ^ (rate (.inr (j,b,c))) := by
    cases b
    · simp only [combine,advanceTriple,Reconstruct.times,power,rate,Bool.false_eq_true,
        if_false,pow_add];ring
    simp only [combine,advanceTriple,Reconstruct.times,power,rate,if_true,quotient,
      Reconstruct.flip,map_mul]
    rw [← quotient_power w e]
    ring
  cases c
  · exact t
  exact (congrArg (fun x : ℂ => imaginary.val*x) t).trans (mul_assoc _ _ _).symm

end SU8.RegularShift
