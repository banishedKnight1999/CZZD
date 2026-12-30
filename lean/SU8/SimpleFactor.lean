import SU8.ThreeRoots
import SU8.SimpleColumn
import SU8.RamifiedLift

/-! Among the six scalar factors from q and d, precisely one vanishes. Its
derivative is nonzero, and the input length is nonzero on all three branches. -/
open Filter Topology SU8.BranchSeries
noncomputable section
namespace SU8.Holomorphic
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {x y w : S} {f g u : ℂ → ℂ} {a z : ℂ} {n : ℕ}

open Polynomial SU8.BranchFiber SU8.BranchResultant SU8.Exceptional

variable {b g₀ : B} {r : Paths}

theorem Three.center (h : Three b z r) :
    Function.Injective (fun i => r i 0) ∧ ∀ i, value b z (r i 0) = 0 := by
  obtain ⟨_,hi,hr⟩ := h.near.self_of_nhds
  exact ⟨hi,by simpa only [add_zero] using hr⟩

theorem Three.apply (h : Three b z r) (i : Fin 3) :
    ∀ᶠ v in 𝓝 0, value b (z+v) (r i v) = 0 := h.near.mono fun _ he => he.2.2 i

theorem Three.contact (h : Three b z r) (hg : g₀.natDegree ≤ 4)
    (hj : eval z (proj 3 2 b (derivative b)) ≠ 0)
    (hs : (proj 3 4 b g₀).Separable) {i : Fin 3} (hi : value g₀ z (r i 0) = 0) :
    deriv (fun v => value g₀ (z+v) (r i v)) 0 ≠ 0 := by
  obtain ⟨x,hx⟩ := expansion (h.analytic i)
  have hc : curve b z t x = 0 := (variable_t.curve hx z b).unique zero_expansion (h.apply i)
  have ho := exact_order h.degree hg hj hs hs.ne_zero PowerSeries.constantCoeff_X hx.start hc hi
  rw [PowerSeries.order_X] at ho
  exact (variable_t.curve hx z g₀).first_ne ho

theorem Three.single (h : Three b z r) (hg : g₀.natDegree ≤ 4)
    (hs : (proj 3 4 b g₀).Separable) (hz : eval z (proj 3 4 b g₀) = 0) :
    ∃! i, value g₀ z (r i 0) = 0 := by
  have hp := h.resultants.self_of_nhds 4 g₀ (by decide) hg
  have hl := h.near.self_of_nhds.1
  rw [add_zero] at hl hp
  rw [hp] at hz
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hl))
  refine ⟨i,hi,fun j hj => h.center.1 ?_⟩
  exact SimpleColumn.unique h.degree hg hs (h.center.2 _) hj (h.center.2 _) hi

theorem Three.absent (h : Three b z r) (hg : g₀.natDegree ≤ 4)
    (hz : eval z (proj 3 4 b g₀) ≠ 0) (i) : value g₀ z (r i 0) ≠ 0 :=
  avoid h.degree hg hz (h.center.2 i)

def component (d : Data) (e : Bool) := if e then d.q else d.d

def member (d : Data) (z : ℂ) (r : Paths) (j : Bool × Fin 3) (v : ℂ) :=
  value (component d j.1) (z+v) (r j.2 v)

variable {d : Data}

theorem exclusive (h : d.Good) (z : ℂ) :
    eval z d.Q ≠ 0 ∨ eval z d.E ≠ 0 := by
  obtain ⟨u,v,e⟩ := h.simple.isCoprime
  apply or_iff_not_imp_left.mpr
  intro a b
  have m := congrArg (evalRingHom z) e
  simp only [coe_evalRingHom,eval_add,eval_mul,not_not.mp a,b,mul_zero,zero_add,eval_one] at m
  exact zero_ne_one m

theorem single (h : d.Good) (k : Three d.b z r) (hz : eval z (d.Q*d.E) = 0) :
    ∃! j, member d z r j 0 = 0 := by
  rw [eval_mul,mul_eq_zero] at hz
  rcases hz with hq|he
  · obtain ⟨i,hi,hu⟩ := k.single h.degreeQ h.simple.of_mul_left hq
    have he := (exclusive h z).resolve_left (not_not.mpr hq)
    refine ⟨(true,i),by simpa [member,component] using hi,?_⟩
    rintro ⟨_|_,j⟩ hj
    · exact (k.absent h.degreeD he j (by simpa [member,component] using hj)).elim
    · exact Prod.ext rfl (hu j (by simpa [member,component] using hj))
  · obtain ⟨i,hi,hu⟩ := k.single h.degreeD h.simple.of_mul_right he
    have hq := (exclusive h z).resolve_right (not_not.mpr he)
    refine ⟨(false,i),by simpa [member,component] using hi,?_⟩
    rintro ⟨_|_,j⟩ hj
    · exact Prod.ext rfl (hu j (by simpa [member,component] using hj))
    · exact (k.absent h.degreeQ hq j (by simpa [member,component] using hj)).elim

end SU8.Holomorphic
