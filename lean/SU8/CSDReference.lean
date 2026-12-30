import SU8.CanonicalBasis

/-! The selected rotations determine the ordered spectrum.
The reference decomposition is used to prove the formulas, without
giving its basis to the circuit. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open Matrix SU8.Selection SU8.Rotation SU8.Fiber SU8.ParamLine SU8.Global SU8.Marker

open SU8.OrderedBasis

abbrev Spectrum := I4 → ℝ
def tags (z : Spectrum) : Vec := fun i => z i
def eigen (u : Angles) : Spectrum := fun i => Real.cos (2*Ang u i)
def sine (u : Angles) : Spectrum := fun i => Real.sin (2*Ang u i)

theorem angle_bound (u : Angles) (i : I4) : 0 ≤ Ang u i ∧ Ang u i ≤ Real.pi/2 := by
  fin_cases i <;> simp [Ang] <;> constructor <;> linarith [u.h0,u.h1,u.h2,u.h3,u.h4]

theorem angle_order (u : Angles) : Monotone (Ang u) := by
  rw [Fin.monotone_iff_le_succ]
  intro j
  fin_cases j
  · exact u.h1
  · exact u.h2
  · exact u.h3

theorem sorted_eigen (u : Angles) : Antitone (eigen u) := by
  intro i j h
  exact Real.cos_le_cos_of_nonneg_of_le_pi
    (by linarith [(angle_bound u i).1]) (by linarith [(angle_bound u j).2])
    (by linarith [angle_order u h])

theorem double_cos (u : Angles) :
    Polar.C u * Polar.C u - Polar.S u * Polar.S u = diagonal (tags (eigen u)) := by
  simp only [Polar.C,Polar.S,diagonal_mul_diagonal,diagonal_sub]
  apply congrArg (fun f : I4 → ℂ => diagonal f)
  funext i
  simp [tags,eigen,Real.cos_two_mul',pow_two]

theorem double_sin (u : Angles) :
    Polar.S u * Polar.C u + Polar.C u * Polar.S u = diagonal (tags (sine u)) := by
  simp only [Polar.C,Polar.S,diagonal_mul_diagonal,diagonal_add]
  apply congrArg (fun f : I4 → ℂ => diagonal f)
  funext i
  rw [tags,sine,Real.sin_two_mul]
  push_cast;ring

structure Reference (d : Samples) where
  u : Angles
  A : M4
  B : M4
  P : M4
  Q : M4
  ha : Un A
  hb : Un B
  hp : Un P
  hq : Un Q
  eq : turned d = diag2 A B * core (Polar.C u) (Polar.S u) * diag2 P Q
  ad : u.a+u.d = Real.pi/2
  bc : u.b+u.c = Real.pi/2
  zero : Marker.F AxisTheorem.generators (B*Aᴴ) = 0

theorem reference (d : Samples) : Nonempty (Reference d) := by
  have f := fits d
  have g : Physical.Pass AxisTheorem.generators (((1:ℝ):ℂ) • down d) := by
    simpa only [Complex.ofReal_one,one_smul] using f.2
  obtain ⟨u,A,B,P,Q,a,b,p,q,w,ad,bc,_,e⟩ := Polar.recover AxisTheorem.generators
    (turned_unit d) (turned_obs d) f.1.1 f.1.2 one_pos g.2.2 g.1 g.2.1
  exact ⟨⟨u,A,B,P,Q,a,b,p,q,w,ad,bc,e⟩⟩

theorem down_det (d : Samples) : (down d).det ≠ 0 := by
  obtain ⟨U,hu,h⟩ := d.2.property.2
  have g := (Reply.certified_proxy hu h).2.2
  exact g (bases d) (fits d).1

variable {d : Samples}
theorem Reference.blocks (r : Reference d) :
    Shows (up d) (tags (eigen r.u)) r.A ∧
    down d = r.B * diagonal (tags (sine r.u)) * r.Aᴴ := by
  have h := turned_obs d
  have c : CS (Polar.C r.u) (Polar.S r.u) := CSD.reference_cs _
  rw [r.eq,obs_right_diag _ r.hp r.hq,c.obs_left,double_cos,double_sin,fromBlocks_inj] at h
  exact ⟨Shows.of_eq r.ha h.1.symm,h.2.2.1.symm⟩

end SU8.CompilerRun
