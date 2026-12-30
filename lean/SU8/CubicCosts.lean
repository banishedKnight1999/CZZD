import SU8.CubicDirection

/-! Exact root comparisons and normalization of the first
root. Only the active chart contributes to the selected direction. -/
open Matrix SU8.Junction SU8.RightAlignment SU8.Fiber SU8.Cartan SU8.Word SU8.Reconstruct
open SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.InputCubic
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open scoped Classical
variable {D : Type} {F : Domain D} {g : D → Data} {x y : D → Col} {a b : D → ℝ}

theorem fields_cost (u : Ok F g) : Ok F (fun d => (g d).fields) := u

theorem rd_cost (u : Ok F x) (v : Ok F y) (r : Reg F a) (s : Reg F b) :
    Ok F (fun d => rd (x d) (y d) (a d) (b d)) :=
  Ok.array fun i => (((v.entry i).real.neg.mul r).add ((u.entry i).real.mul s)).ok

theorem ru_cost (u : Ok F x) (v : Ok F y) (r : Reg F a) (s : Reg F b) :
    Ok F (fun d => ru (x d) (y d) (a d) (b d)) :=
  Ok.array fun i => (((u.entry i).real.mul r).add ((v.entry i).real.mul s)).ok

theorem cof_cost (u : Ok F x) (v : Ok F y) : Ok F (fun d => cof (x d) (y d)) := by
  apply Ok.array
  intro i
  simp only [term]
  exact ((u.entry i).real.mul (Reg.prod _ (w:=fun j d => y d j) fun j _ =>
    (v.entry j).real)).ok

theorem equation (u : Ok F g) : Formula F (fun d r => cubic (g d) 1 r = 0) := by
  intro J G e r h k
  have t := (fields_cost u).pull h
  exact (RealBasis.dot_cost (RegularShift.row_cost t.snd.snd.snd)
    (cof_cost t.fst (rd_cost t.snd.fst t.snd.snd.fst (Reg.one G) k.real))).eq (Reg.zero G)

variable {m : Samples → Data}

theorem chart_cost (u : Ok live m) (v : ∀ d, Valid (m d)) :
    Reg live (fun d => chart (m d) (v d)) := by
  let p (d : Samples) (r : ℝ) := cubic (m d) 1 r = 0
  have a : Formula live p := equation u
  have b : Formula live (fun d r => (HasFinite (m d) → Earliest id (p d) r) ∧
      (¬ HasFinite (m d) → r = 0)) := by
    intro J G e r h k
    have z := h.test a.exists_test
    exact (z.imp (a.earliest Key.real h k)).and (z.not.imp (k.real.eq (Reg.zero G)))
  apply Ok.real
  apply b.unique (selectable problem8)
  intro d r
  by_cases t : HasFinite (m d)
  · simp only [t,true_implies,not_true_eq_false,false_implies,and_true]
    exact ⟨fun k => k.unique Function.injective_id (first (v d) t),
      fun e => e.symm ▸ first (v d) t⟩
  simp [t,chart]

theorem half_cost {a' : Samples → ℝ} (u : Reg live a') :
    Ok live (fun d => ParamLine.half (a' d)) := by
  have t := live_sqrt ((Reg.one live).add (u.pow 2))
  exact Ok.subtype (Ok.complex ((Reg.one live).div t) (u.div t))

theorem direction_cost (u : Ok live m) (v : ∀ d, Valid (m d)) :
    Ok live (fun d => direction (m d) (v d)) := by
  have t : Test live (fun d => HasFinite (m d)) := (equation u).exists_test
  exact Ok.branch t (half_cost (chart_cost u v)) (Ok.subtype (Ok.I live))

end SU8.InputCubic
