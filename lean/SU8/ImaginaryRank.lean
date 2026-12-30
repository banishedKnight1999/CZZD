import SU8.RotatedTerms

/-! The imaginary interaction has rank at most one. The real
part obeys the two plane constraints, or has rank at most one itself. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.OutputBoundary
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.RightPlane SU8.RightTilt SU8.LeftBorder
variable {x y z u v m n p q : V 3} {H Z K : Pair}
open SU8.QuaternionLift (cross perpendicular area cross_cost)
variable {A B' : Single} {a b : ℂ}

theorem plane_term (f : Un A) (g : Un B') (e : Z = longitudinal A B' a b) (z : Z ≠ 0)
    (i : Fin 3) (h : 2 ≠ i) (r : ℝ) :
    within (rowDir Z) (rightDir Z) (component A B' i r) := by
  have t : Pure Z := by rw [e];exact component_pure _ _ _ _
  have d := strength_pos t z
  have u : joint Z =
      (((strength Z)⁻¹ * zPart a b:ℝ):ℂ) • tensor (pauli A 2) (pauli B' 2) := by
    rw [Complex.ofReal_mul,Complex.ofReal_inv,MulAction.mul_smul]
    change _ = (strength Z:ℂ)⁻¹ • longitudinal A B' a b
    rw [← e]
    exact ((inv_smul_eq_iff₀ (show (strength Z:ℂ) ≠ 0 by exact_mod_cast d.ne')).mpr (scaled t)).symm
  have v := collinear (p:=rowDir Z) (q:=rightDir Z) (u:=pauli A 2) (v:=pauli B' 2)
    (a:=(strength Z)⁻¹ * zPart a b) u
    (row_unit Z) (right_unit t z)
  rw [component,← tensor_scale]
  apply within_tensor (row_unit Z) (right_unit t z)
  · apply v.1
    rw [dotProduct_smul,pauli_dot f,if_neg h,smul_zero]
  · apply v.2
    rw [pauli_dot g,if_neg h]

structure Form (K : Pair) : Prop where
  restore : K = expand (realPart K) (scalar K) (imaginary K)
  herm : (realPart K)ᴴ = realPart K
  traceless : (realPart K).trace = 0
  one : Pure (imaginary K)
  vanishes : imaginary K = 0 → Pure (realPart K)
  planes : imaginary K ≠ 0 → within (rowDir (imaginary K)) (rightDir (imaginary K)) (realPart K)

theorem structure_of (u : K ∈ SU P) (s : K = RightLayers.dual K) (t : K.trace.re = 0) : Form K := by
  obtain ⟨A,B',a,b,hA,hB,hk⟩ := local_parity u s t
  have f := uu hA
  have g := uu hB
  have v := uu u
  rw [hk] at v
  have h := recover_unit (tensor_unit f g) v
  have e := hk.trans (rotated_terms f g a b)
  obtain ⟨l,r,z⟩ := parts_eq e (h_adj _ _ _ _) (component_adj _ _ _ _)
    (h_tr _ _ _ _) (component_tr _ _ _ _)
  constructor
  · rwa [l,r,z]
  · rw [l];exact h_adj _ _ _ _
  · rw [l];exact h_tr _ _ _ _
  · rw [z];exact component_pure _ _ _ _
  · rw [l,z];exact h_pure f g h
  intro n
  rw [l,horizontal]
  exact within_add (plane_term f g z n 0 (by decide) _) (plane_term f g z n 1 (by decide) _)

theorem pure_of_hermitian (u : K ∈ SU P) (s : K = RightLayers.dual K) (t : K.trace.re = 0)
    (e : Kᴴ = K) : Pure K := by
  have h := structure_of u s t
  have a := h.restore
  rw [a] at e
  obtain ⟨x,y,b⟩ := h.one
  have d : (imaginary K)ᴴ = imaginary K := by rw [b,tensor_adj_eq]
  have g : trace (imaginary K) = 0 := by rw [b,tensor_tr]
  obtain ⟨r,q⟩ := hermitian_iff h.herm d g e
  rw [r,q] at a
  simp [expand] at a
  exact a.symm ▸ h.vanishes q

end SU8.OutputBoundary
