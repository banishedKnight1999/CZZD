import SU8.AnchorEquations
import SU8.MarkerChecks

/-! Interpolate the degree-three column and reduce the other
columns in its quotient. The inverse tests are over the packed
coefficient ring, where arbitrary nonzero elements need not be units. -/
open Polynomial SU8.Residue SU8.PackedCubic SU8.PackedLane SU8.PackedFactors
open SU8.ProxySymbols SU8.ProxyResidue SU8.GaussianPoly SU8.CoreEquations
open SU8.AnchorEquations SU8.CubicRing SU8.PolarPolynomial SU8.MarkerChecks
noncomputable section
namespace SU8.PackedRecovery
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

def column (d : K) := cut d ∘ symbolic.b.coeff
def horner (p : ℕ → D) (x : D) := p 0 + p 1*x + p 2*x^2 + p 3*x^3

theorem six : (841:D)*6 = 1 := by
  apply PackedLane.Word.ext
  decide +kernel

theorem cancel {x y : D} (h : 6*x = 6*y) : x = y := by
  have e := congrArg (fun a : D => 841*a) h
  simpa only [← mul_assoc,six,one_mul] using e

theorem interpolate {p r : ℕ → D}
    (h₀ : horner p 0 = horner r 0) (h₁ : horner p 1 = horner r 1)
    (h₂ : horner p 2 = horner r 2) (h₃ : horner p 3 = horner r 3) :
    p 0 = r 0 ∧ p 1 = r 1 ∧ p 2 = r 2 ∧ p 3 = r 3 := by
  unfold horner at *
  refine ⟨?_,cancel ?_,cancel ?_,cancel ?_⟩
  · simpa using h₀
  · linear_combination -11*h₀ + 18*h₁ - 9*h₂ + 2*h₃
  · linear_combination 6*h₀ - 15*h₁ + 12*h₂ - 3*h₃
  · linear_combination -h₀ + 3*h₁ - 3*h₂ + h₃

variable {d : K}

theorem sample_value (hd : d ≠ 0) (v : D) : PackedCubic.sample v = 2*horner (column d) v := by
  have h := congrArg Terms.b (combined inject hd variableZ v)
  have hb : symbolic.b.natDegree ≤ 3 := Weight.input_degree (real_bound (raw vars)).b
  have t := row_point (inject.comp (atResidue d)) variableZ v _ hb
  rw [← base_cut] at t
  change points _ _ _ symbolic.b + points _ _ _ symbolic.b = PackedCubic.sample v at h
  rw [← h,← two_mul,t]
  simp only [horner,column,Function.comp_apply,Finset.sum_range_succ,Finset.sum_range_zero,
    zero_add,pow_zero,mul_one,pow_one]

theorem recover (hd : d ≠ 0) :
    column d 0 = b₀ ∧ column d 1 = b₁ ∧ column d 2 = b₂ ∧ column d 3 = b₃ := by
  have ok (v : D) (h : PackedCubic.sample v = target v) :
      horner (column d) v = horner coefficients v := by
    have e : 2*horner (column d) v = 2*horner coefficients v := (sample_value hd v).symm.trans h
    have y := congrArg (fun a : D => 505*a) e
    simpa only [← mul_assoc,half_base,one_mul] using y
  exact interpolate (ok 0 test0) (ok 1 test1) (ok 2 test2) (ok 3 test3)

theorem law (hd : d ≠ 0) : Law (column d) relation := by
  obtain ⟨a,b,c,e⟩ := recover hd
  refine ⟨e.symm ▸ lawful.unit,?_⟩
  intro i
  rw [e]
  have he : column d i.val = coefficients i.val := by
    fin_cases i
    · exact a
    · exact b
    · exact c
  rw [he]
  exact lawful.rel i

def read (d : K) := points (includeK.comp (atResidue d)) z c

theorem read_eq (d : K) (p : Weight.Two A) :
    read d p = eval₂RingHom (emb relation) (gen relation) (p.map (cut d)) := by
  change _ = eval₂ _ _ _
  rw [eval₂_map]
  rw [post_cut]
  rfl

end SU8.PackedRecovery
