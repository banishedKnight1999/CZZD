import SU8.SpectrumHeight

/-! Real and imaginary coordinate eliminants with fixed integer
coefficient formulas. Each contains all the desired coordinates.
Additional candidates are allowed at this stage. -/
open Polynomial SU8.BitCost SU8.IsolationDisk SU8.ComplexHeight
open scoped ComplexConjugate
noncomputable section
namespace SU8.SpectrumHeight
set_option maxHeartbeats 1150000

attribute [local instance] inst

variable {n : ℕ}

theorem scaled_const (c : Ring) : Scaled Ring (algebraMap Ring (Family n) c) :=
  scaled_rational _ c 1 (by simp) (by simp)

theorem scaled_half : Scaled Ring (fun _ : Point n => (1/2:ℂ)) := by
  refine scaled_rational _ 1 2 ?_ ?_
  · rw [isUnit_iff_exists_inv]
    refine ⟨fun _ => 1/2,?_⟩
    funext x
    simp only [map_ofNat,Pi.mul_apply,Pi.ofNat_apply,Pi.one_apply]
    norm_num
  · funext x
    simp only [map_ofNat,map_one,Pi.mul_apply,Pi.ofNat_apply,Pi.one_apply]
    norm_num

theorem scaled_i [Nonempty (Point n)] : Scaled Ring (fun _ : Point n => Complex.I) := by
  let f (i : Fin 2) := algebraMap Ring (Family n) (if i = 0 then 1 else 0)
  refine scaled_choice f (fun i => scaled_const _) ?_
  funext x
  simp [Fin.sum_univ_two,f,Complex.I_sq]

def component (s : Bool) (z : ℂ) : ℝ := if s then z.im else z.re

theorem scaled_coord [Nonempty (Point n)] (s : Bool) :
    Scaled Ring (fun a : Point n => (component s a.z:ℂ)) := by
  have hz : Scaled Ring (fun a : Point n => a.z) := root Point.first
  have hc : Scaled Ring (fun a : Point n => conj a.z) := root (fun a => conjugate a.first)
  cases s with
  | false =>
    have e : (fun a : Point n => (component false a.z:ℂ)) =
        ((fun a : Point n => a.z) + (fun a : Point n => conj a.z)) * (fun _ => 1/2) := by
      funext a
      simp [component,Complex.add_conj];ring
    rw [e]
    exact scaled_mul (scaled_add hz hc) scaled_half
  | true =>
    have e : (fun a : Point n => (component true a.z:ℂ)) =
        (((fun a : Point n => conj a.z) + -(fun a : Point n => a.z)) *
          (fun _ => Complex.I)) * (fun _ => 1/2) := by
      funext a
      apply Complex.ext <;> simp [component]
      ring
    rw [e]
    exact scaled_mul (scaled_mul (scaled_add hc (scaled_neg hz)) scaled_i) scaled_half

theorem coordinates (n : ℕ) (s : Bool) :
    ∃ fs : List (Formula ℕ), ∀ (p : ℤ[X]) (v : ℕ), p.natDegree = n → p ≠ 0 →
      1 ≤ v → RootFamily.small p v → ∀ z, zeroAt p z →
      presents (weight fs*v) (fs.map (run p.coeff)) (component s z) := by
  cases isEmpty_or_nonempty (Point n) with
  | inl h =>
    refine ⟨[],?_⟩
    intro p _ hn hp _ _ z hz
    exact isEmptyElim (show Point n from ⟨p,hp,hn,z,z,hz,hz⟩)
  | inr h =>
    obtain ⟨fs,hf⟩ := real_height (scaled_coord (n:=n) s)
    refine ⟨fs,?_⟩
    intro p v hn hp hv hs z hz
    let a : Point n := ⟨p,hp,hn,z,z,hz,hz⟩
    exact hf p.coeff v hv hs (Pi.evalRingHom (fun _ => ℂ) a) rfl _ rfl

end SU8.SpectrumHeight
