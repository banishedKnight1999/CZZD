import SU8.RightMeridian
import SU8.RightAxisPair

/-! # The prescribed-meridian right boundary in original coordinates -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan
open SU8.Reconstruct SU8.CenterBridge SU8.AxisPlane SU8.RightLayers
open SU8.LeftBorder
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.RightPlane

theorem axis_unit {a : Single} (h : Vec a) (hu : Un (a ⊗ₖ (1:Single))) : Axis a := by
  rw [Un,tensor_adj,← mul_kronecker_mul,conjTranspose_one,Matrix.one_mul] at hu
  have h' : Un a := by
    rw [Un]
    ext i j
    have e := congrArg (fun X : Pair => X (i,0) (j,0)) hu
    simpa [kroneckerMap_apply,Matrix.one_apply] using e
  obtain ⟨L,hl,he⟩ := axis_diagonal h.1 h.2 h'
  refine ⟨h,?_⟩
  rw [he,det_mul,det_mul,det_conjTranspose,(cert.mp hl).2,star_one,one_mul,mul_one]
  simp [pauliZ,det_fin_two]

theorem realize {U : Single} {u ξ η s t : Circle} (hu : Un U)
    (hn : U * eqAxis u * Uᴴ = basis ξ s * pauliZ * (basis ξ s)ᴴ) (z : Circle) :
    twist ξ η s t z =
      (U ⊗ₖ basis η t) * motion u z * (U ⊗ₖ basis η t)ᴴ := by
  have hab := tensor_unit hu (basis_unit η t)
  rw [twist,zz_spin,interaction,motion,mul_add,mul_add,add_mul,add_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.mul_one,(twoBasis_unit _ _ _ _).right,hab.right]
  rw [twoBasis,tensor_adj,tensor_adj,← mul_kronecker_mul,← mul_kronecker_mul,
    ← mul_kronecker_mul,← mul_kronecker_mul,hn]

theorem restore_effect {U W : Single} (hw : Un W) (b : ℂ) (c : ℝ) :
    (U ⊗ₖ W) * effect b c * (U ⊗ₖ W)ᴴ =
      (U * bare b * Uᴴ) ⊗ₖ (1:Single) + (U * pauliZ * Uᴴ) ⊗ₖ (W * ((c:ℂ) • pauliZ) * Wᴴ) := by
  rw [effect,mul_add,add_mul,tensor_adj,← mul_kronecker_mul,← mul_kronecker_mul,
    ← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,hw.right]

theorem restore_motion {A : Pair} (ha : Un A) (E K : Pair) :
    (A * E * Aᴴ)ᴴ * (A * K * Aᴴ) * (A * E * Aᴴ) = A * (Eᴴ * K * E) * Aᴴ := by
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Aᴴ A,show Aᴴ*A=1 from ha,Matrix.one_mul,
      ← Matrix.mul_assoc Aᴴ A,show Aᴴ*A=1 from ha,Matrix.one_mul]

/-- (9.11), with the phase and first meridian in the required order. -/
theorem common_meridian {v d w : Single} (hv : Vec v) (hd : Axis d) (hw : Vec w)
    (ho : trace (v*d) = 0) (he : Un (v ⊗ₖ (1:Single) + d ⊗ₖ w)) :
    ∃ η : Circle, ∀ ξ : Circle, ∃ (s t z : Circle) (a : Single), Axis a ∧
      (twist ξ η s t z)ᴴ * (v ⊗ₖ (1:Single) + d ⊗ₖ w) * twist ξ η s t z =
      a ⊗ₖ (1:Single) := by
  obtain ⟨U,hu,hz⟩ := axis_basis hd
  obtain ⟨b,hb⟩ := perpendicular hv ho (uu hu) hz
  obtain ⟨η,t,c,hc⟩ := coordinates hw
  refine ⟨η,fun ξ => ?_⟩
  obtain ⟨u,s,hs⟩ := fixed hu ξ
  obtain ⟨z,q,hq⟩ := motion_solve u b c
  have hh := tensor_unit (uu hu) (basis_unit η t)
  have ht := twist_unit ξ η s t z
  have eq : (twist ξ η s t z)ᴴ * (v ⊗ₖ (1:Single) + d ⊗ₖ w) * twist ξ η s t z =
      (U * bare q * Uᴴ) ⊗ₖ (1:Single) := by
    rw [hb,← hz,hc,← restore_effect (basis_unit η t),realize (uu hu) hs,
      restore_motion hh,hq,tensor_adj,← mul_kronecker_mul,← mul_kronecker_mul,
      Matrix.mul_one,(basis_unit η t).right]
  have he' := (ht.adj.mul he).mul ht
  rw [eq] at he'
  refine ⟨s,t,z,_,axis_unit ?_ he',eq⟩
  have hj : (bare q)ᴴ = bare q := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [bare,Complex.star_def]
  constructor
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hj,Matrix.mul_assoc]
  · rw [trace_mul_cycle,show Uᴴ * U = 1 from uu hu,Matrix.one_mul]
    simp [bare,trace,Fin.sum_univ_two]

end SU8.RightPlane
