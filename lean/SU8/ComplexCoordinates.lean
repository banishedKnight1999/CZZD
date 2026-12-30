import SU8.CheckedCoordinates

/-! Complex arithmetic uses two real coordinates. Square
roots and phase choices can impose their real sign constraints
before any digits are rounded. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

variable {D H J α β γ : Type} {F : Domain D} {G : Domain H} {e : D → H}

open scoped ComplexConjugate

instance complexCoordinates : Coordinates ℂ where
  check F z := Reg F (fun d => (z d).re) ∧ Reg F (fun d => (z d).im)
  substitute g h := ⟨g h.1,g h.2⟩

variable {a b : D → ℂ}

theorem Ok.re (h : Ok F a) : Reg F (fun d => (a d).re) :=
  (show Reg F (fun d => (a d).re) ∧ Reg F (fun d => (a d).im) from h).1

theorem Ok.im (h : Ok F a) : Reg F (fun d => (a d).im) :=
  (show Reg F (fun d => (a d).re) ∧ Reg F (fun d => (a d).im) from h).2

theorem Ok.complex (r : Reg F (fun d => (a d).re)) (s : Reg F (fun d => (a d).im)) :
    Ok F a := ⟨r,s⟩

theorem Reg.cx {f : D → ℝ} (a : Reg F f) : Ok F (fun d => (f d:ℂ)) :=
  ⟨a,Reg.zero F⟩

theorem Ok.I (F : Domain D) : Ok F (fun _ => Complex.I) := ⟨Reg.zero F,Reg.one F⟩

instance complexSolvable : Solvable ℂ := by
  refine Solvable.of_surjection (fun z : ℝ × ℝ => Complex.mk z.1 z.2)
    (fun z => ⟨(z.re,z.im),rfl⟩) ?_
  intro H G x h
  exact ⟨h.fst,h.snd⟩

instance complexChecked : Checked ℂ where
  eq a b := ((a.re.eq b.re).and (a.im.eq b.im)).congr fun _ => Complex.ext_iff.symm
  branch h a b := Ok.complex
    ((Reg.branch h a.re b.re).congr fun _ => by split <;> rfl)
    ((Reg.branch h a.im b.im).congr fun _ => by split <;> rfl)

theorem Ok.cneg (h : Ok F a) : Ok F (fun d => -a d) :=
  ⟨h.re.neg,h.im.neg⟩

theorem Ok.cadd (h : Ok F a) (g : Ok F b) : Ok F (fun d => a d + b d) :=
  ⟨h.re.add g.re,h.im.add g.im⟩

theorem Ok.cmul (h : Ok F a) (g : Ok F b) : Ok F (fun d => a d * b d) := by
  apply Ok.complex
  · simp only [Complex.mul_re];exact (h.re.mul g.re).sub (h.im.mul g.im)
  · simp only [Complex.mul_im];exact (h.re.mul g.im).add (h.im.mul g.re)

theorem Ok.conj (h : Ok F a) : Ok F (fun d => conj (a d)) :=
  ⟨h.re,h.im.neg⟩

theorem Ok.ns (h : Ok F a) : Reg F (fun d => Complex.normSq (a d)) :=
  (h.re.mul h.re).add (h.im.mul h.im)

theorem Ok.cinv (h : Ok F a) : Ok F (fun d => (a d)⁻¹) := by
  apply Ok.complex
  · simp only [Complex.inv_re];exact h.re.div h.ns
  · simp only [Complex.inv_im];exact h.im.neg.div h.ns

theorem Ok.unit (h : Ok F a) : Test F (fun d => ‖a d‖ = 1) := by
  apply (h.ns.eq (Reg.one F)).congr
  intro d
  rw [Complex.normSq_eq_norm_sq]
  exact ⟨fun t => by nlinarith [norm_nonneg (a d)],fun t => by rw [t,one_pow]⟩

end SU8.SignTable
