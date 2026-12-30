import SU8.BasisStep
import SU8.FiniteSelection

/-! Cost of selecting the first nonzero residual, normalizing it
and installing the requested column. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.OrderedBasis
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

open scoped Classical

variable {T : Samples → M4} {c : Samples → Vec} {w : Samples → Vec}

theorem vector_zero : Ok live (fun _ => (0:Vec)) :=
  Ok.array fun _ => Ok.zero live ℂ

theorem axis_cost (k : I4) : Ok live (fun _ => axisVec k) := by
  apply Ok.array
  intro i
  by_cases e : i = k
  · subst i
    simp only [axisVec,Pi.single_eq_same]
    exact Ok.one live ℂ
  simp only [axisVec,Pi.single_eq_of_ne e]
  exact Ok.zero live ℂ

theorem residual_cost (a : Ok live T) (b : Ok live c) (k j : I4) :
    Ok live (fun d => residual (T d) (c d) k j) := by
  apply Ok.array
  intro i
  have e := (Test.const live (k ≤ i)).and ((b.entry i).eq (b.entry k))
  exact Ok.branch e (a.cell j i).conj (Ok.zero live ℂ)

theorem pick_cost (a : Ok live T) (b : Ok live c) (u : ∀ d, Un (T d)) (k j : I4) :
    Test live (fun d => pick (T d) (c d) k = j) := by
  have e (i : I4) := (residual_cost a b k i).eq vector_zero
  have f := Test.univ (w:=fun i d => i < j → residual (T d) (c d) k i = 0)
    fun i => (Test.const live (i < j)).imp (e i)
  exact ((e j).not.and f).congr fun d => (pick_unique (u d)).symm

theorem normed_cost (a : Ok live w) : Ok live (fun d => normed (w d)) := by
  have h : Reg live (fun d => mass (w d)) :=
    Reg.sum _ (w:=fun i d => Complex.normSq (w d i)) fun i _ => (a.entry i).ns
  exact Ok.array fun i => ((a.entry i).mul (live_sqrt h).cx.cinv).congr
    fun _ => (div_eq_mul_inv _ _).symm

theorem candidate_cost (a : Ok live T) (b : Ok live c) (u : ∀ d, Un (T d)) (k : I4) :
    Ok live (fun d => candidate (T d) (c d) k) :=
  normed_cost (Ok.select (pick_cost a b u k) (residual_cost a b k))

theorem reflect_cost (a : Ok live w) (k : I4) : Ok live (fun d => reflect k (w d)) := by
  have e : Ok live (fun d => diff k (w d)) :=
    Ok.array fun j => ((axis_cost k).entry j).sub (a.entry j)
  have g : Ok live (fun d => outer (diff k (w d))) :=
    Ok.matrix fun i j => (e.entry i).mul (e.entry j).conj
  exact (Ok.one live M4).sub (g.scale ((Ok.one live ℂ).sub (a.entry k).conj).cinv)

theorem update_cost (a : Ok live T) (b : Ok live c) (u : ∀ d, Un (T d)) (k : I4) :
    Ok live (fun d => update (T d) (c d) k) :=
  reflect_cost (candidate_cost a b u k) k

end SU8.OrderedBasis
