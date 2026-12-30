import SU8.BellOrder

/-! Read the XY parity coordinates after rotating the first
phase with real square to the last Cartan position. -/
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
def doubleSine (z : Circle) := (z.val^2).im
def realChart (K : Pair) (a : K ∈ SU P) := choose doubleSine (raw (toBell K) (bell_special a))
def value (a : Chart) (i : Fin 4) := conj a.z.val * signs a.x a.y a.z i

variable {K : Pair} {a : Chart}
theorem real_correct (h : K ∈ SU P) : Correct (toBell K) (realChart K h) :=
  (raw_ok (bell_special h)).choose_ok _

theorem real_last (h : K ∈ SU P) (t : (trace (K * dual K)).im = 0) :
    doubleSine (realChart K h).z = 0 := by
  have b := raw_ok (bell_special h)
  rw [RightLayers.dual,← trace_bell,b.identify,trace_diag b.left b.right,trace_im,
    mul_eq_zero,mul_eq_zero,mul_eq_zero] at t
  apply last
  rcases t with ((u|u)|u)|u
  · norm_num at u
  · exact Or.inl u
  · exact Or.inr (Or.inl u)
  exact Or.inr (Or.inr u)

theorem read_value {a : Chart} {p q : ℂ}
    (e : diagonal (signs a.x a.y a.z) = a.z.val • diagonal (RightPlane.spectrum p q)) :
    value a 1 = p ∧ value a 0 = q := by
  have t (i : Fin 4) : value a i = RightPlane.spectrum p q i := by
    have y := congrArg (fun T : M4 => T i i) e
    simp only [diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul] at y
    rw [value,y,← mul_assoc,conj_unit,one_mul]
  exact ⟨t 1,t 0⟩

theorem parity_form (u : Correct (toBell K) a) (h : doubleSine a.z=0) :
    K = a.z.val • (toPair a.L * coreXY (value a 1) (value a 0) * toPair a.R) := by
  obtain ⟨p,q,e⟩ := factor_phase a.x a.y a.z h
  obtain ⟨r,s⟩ := read_value (a:=a) e
  have hh (M : M4) : toPair (a.z.val • M) = a.z.val • toPair M := by
    rw [toPair,toPair,Matrix.mul_smul,Matrix.smul_mul]
  rw [r,s,← pair_bell K,u.identify,e,pair_mul,pair_mul,hh,spectrum_core,
    Matrix.mul_smul,Matrix.smul_mul]

end SU8.BellOrder
