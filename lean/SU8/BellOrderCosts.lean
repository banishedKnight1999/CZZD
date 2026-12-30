import SU8.BellOrder

/-! The signed permutation costs two scalar tests and fixed
matrix operations on the ordered magic basis. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.BellOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.CompiledCartan SU8.RightPlane SU8.LeftBorder SU8.Marker
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
variable {a : D₀ → Chart} {W : Samples → M4}

theorem fields_cost (h : Ok F a) : Ok F (fun d => (a d).fields) := h

instance chartChecked : Checked Chart where
  eq p q := ((fields_cost p).eq (fields_cost q)).congr fun _ => by
    exact (show Function.Injective Chart.fields from by
      intro x y; cases x; cases y; simp [Chart.fields]).eq_iff
  branch := by
    intro J G p t x y h i j
    change Ok G (fun d => (if p d then x d else y d).fields)
    exact (Ok.branch h (fields_cost i) (fields_cost j)).congr fun _ => by split <;> rfl

theorem raw_cost (p : Ok live W) (s : ∀ d, Special (W d)) :
    Ok live (fun d => raw (W d) (s d)) := by
  have t := coordinates_cost p s
  change Ok live (fun d => (raw (W d) (s d)).fields)
  exact (leftO_cost p s).pair ((rightO_cost p s).pair
    ((t.entry 0).pair ((t.entry 1).pair (t.entry 2))))

theorem advance_cost (h : Ok F a) : Ok F (fun d => advance (a d)) := by
  have b := fields_cost h
  have c := b.snd.snd
  change Ok F (fun d => (advance (a d)).fields)
  exact (b.fst.mul (shift_cost F)).pair (((shift_cost F).adj.mul b.snd.fst).pair
    (c.snd.fst.pair (c.snd.snd.pair c.fst)))

theorem choose_cost (h : Ok F a) (f : Circle → ℝ)
    (u : ∀ {z : D₀ → Circle}, Ok F z → Reg F (fun d => f (z d))) :
    Ok F (fun d => choose f (a d)) := by
  have b := (fields_cost h).snd.snd
  exact Ok.branch ((u b.fst).eq (Reg.zero F)) (advance_cost h)
    (Ok.branch ((u b.snd.fst).eq (Reg.zero F)) (advance_cost (advance_cost h)) h)

theorem signs_cost (h : Ok F a) :
    Ok F (fun d => signs (a d).x (a d).y (a d).z) := by
  have b := (fields_cost h).snd.snd
  have x := b.fst.val
  have y := b.snd.fst.val
  have z := b.snd.snd.val
  apply Ok.array
  intro j;fin_cases j
  · exact (x.conj.mul y.conj).mul z.conj
  · exact (x.conj.mul y).mul z
  · exact (x.mul y.conj).mul z
  exact (x.mul y).mul z.conj

end SU8.BellOrder
