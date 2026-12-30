import SU8.BellProblem

/-! Linked square roots with determinant one. For a symmetric
matrix the spectrum itself fixes the diagonal. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.CompiledCartan
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

open SU8.OrderedBasis SU8.Cartan SU8.Word SU8.Reconstruct SU8.Circuit
open scoped Kronecker
variable {W : M4} {d : Vec}
def FitsDiagonal (W : M4) (f d : Vec) :=
  Special (diagonal d) ∧ (Wᵀ = W → d = f) ∧
    (Wᵀ ≠ W → diagonal d * diagonal d = diagonal f)

def diagKey := tupleKey I4 complexKey

theorem fitting (h : Special W) : ∃ v, FitsDiagonal W (spectrum W h) v := by
  have u := spectrum_ok h
  by_cases b : Wᵀ=W
  · exact ⟨_,u,fun _ => rfl,fun e => (e b).elim⟩
  obtain ⟨v,hv,e,f⟩ := signed_root _ u.1 u.2
  exact ⟨v,⟨hv,e⟩,fun t => (b t).elim,fun _ => f⟩

open Polynomial in
theorem finite_squares (f : Vec) : {v : Vec | diagonal v * diagonal v = diagonal f}.Finite := by
  have a (j : I4) : {z : ℂ | z^2 = f j}.Finite := by
    have e : (X^2-C (f j) : ℂ[X]) ≠ 0 := by
      intro g
      have b := natDegree_X_pow_sub_C (n:=2) (r:=f j)
      rw [g,natDegree_zero] at b;omega
    simpa only [IsRoot,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using finite_setOf_isRoot e
  apply (Set.Finite.pi' a).subset
  intro v b i
  change diagonal v * diagonal v = diagonal f at b
  change v i^2 = _
  rw [diagonal_mul_diagonal] at b
  simpa [pow_two] using congrFun (congrFun b i) i

theorem choices_finite (W : M4) (f : Vec) : {v | FitsDiagonal W f v}.Finite := by
  by_cases b : Wᵀ=W
  · exact (Set.finite_singleton f).subset fun _ g => g.2.1 b
  exact (finite_squares f).subset fun _ g => g.2.2 b

theorem first_diagonal (h : Special W) :
    ∃ v, Earliest diagKey (FitsDiagonal W (spectrum W h)) v :=
  earliest_exists diagKey (choices_finite _ _) (fitting h)

def phases (W : M4) (h : Special W) := (first_diagonal h).choose

theorem phases_ok (h : Special W) :
    FitsDiagonal W (spectrum W h) (phases W h) := (first_diagonal h).choose_spec.1

theorem fits_test {J : Type} {F : Domain J} {A : J → M4} {f : J → Vec} (a : Ok F A) (u : Ok F f) :
    Formula F (fun j => FitsDiagonal (A j) (f j)) := by
  intro D G e v b w
  have t := a.pull b
  have y := u.pull b
  have m := t.transpose.eq t
  have d := w.diag
  exact (d.isUnitary.and (d.det.eq (Ok.one G ℂ))).and ((m.imp (w.eq y)).and
    (m.not.imp ((d.mul d).eq y.diag)))

theorem phases_cost {X : Samples → M4} (x : Ok live X) (h : ∀ d, Special (X d)) :
    Ok live (fun d => phases (X d) (h d)) :=
  (fits_test x (spectrum_cost x h)).from_least (Key.complex.tuple I4) (selectable problem8)
    (tupleKey_injective I4 complexKey_injective) fun d => (first_diagonal (h d)).choose_spec

end SU8.CompiledCartan
