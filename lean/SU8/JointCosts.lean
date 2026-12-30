import SU8.JointBasis

/-! Cost of the real-first joint diagonalization, including
basis selection and the orientation correction. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.OrderedBasis
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

open SU8.Cartan SU8.Circuit
variable {H T U : M4} {c : Vec}
theorem joint_test {J : Type} {F : Domain J} {A : J → M4} (a : Ok F A) :
    Formula F (fun j => Joint (A j)) := by
  intro D G e y h t
  have b : Test G (fun d => Monotone (complexKey ∘ (y d).1)) := by
    apply (Test.univ (w:=fun i d => ∀ j, i ≤ j → complexKey ((y d).1 i) ≤
      complexKey ((y d).1 j)) fun i => Test.univ
        (w:=fun j d => i ≤ j → complexKey ((y d).1 i) ≤ complexKey ((y d).1 j)) fun j =>
          (Test.const G _).imp (Key.complex.le (t.fst.entry i) (t.fst.entry j))).congr
    intro d
    exact ⟨fun w _ _ u => w _ _ u,fun w _ _ u => w u⟩
  exact b.and ((t.snd.adj.eq t.snd.transpose).and (Shows.test (a.pull h) t.fst t.snd))

theorem orientation_cost {J : Type} {F : Domain J} {X : J → M4} (t : Ok F X) :
    Ok F (fun j => orient (X j)) := by
  apply t.mul
  apply Ok.diag
  apply Ok.array
  intro i
  fin_cases i
  · exact Ok.one F ℂ
  · exact Ok.one F ℂ
  · exact Ok.one F ℂ
  exact t.det

theorem solved_cost {X : Samples → M4} (a : Ok live X) (h : ∀ d, RealSymmetricSolve (X d)) :
    Ok live (fun d => solved (X d) (h d)) := by
  obtain ⟨p,t,m⟩ := (joint_test a).witness (selectable problem8) fun d => joint_exists (h d)
  apply (t.fst.pair (orientation_cost (columns_cost t.snd t.fst
    (fun d => (m d).2.2.1) 4))).congr
  exact fun d => (solved_eq (h d) (m d)).symm

end SU8.OrderedBasis
