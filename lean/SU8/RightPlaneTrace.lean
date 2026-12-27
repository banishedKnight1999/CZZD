import SU8.RightPlaneDef
import SU8.SymPair
import SU8.LeftBorder

/-! # Vanishing spin trace and a Cartan circle with real square

We rotate the Bell coordinates by a proper permutation.  Whichever
factor has zero doubled sine, the third factor can be chosen that way.
-/

open Matrix SU8.Word SU8.Cartan SU8.Fiber SU8.Marker SU8.Selection
open SU8.LeftBorder SU8.RightLayers
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.RightPlane

theorem trace_bell (K : Pair) :
    trace (toBell K * (toBell K)ᵀ) = trace (K * (J * Kᵀ * J)) := by
  have h : (magicᴴ)ᵀ = J * magic := by
    have he := congrArg Matrix.transpose magic_spin
    rw [transpose_mul,j_sym,transpose_transpose] at he
    conv_rhs => rw [← he,← Matrix.mul_assoc,SymPair.spin_laws.2,Matrix.one_mul]
  rw [toBell,transpose_mul,transpose_mul,h,← magic_spin]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc magic magicᴴ,magic_cogram,Matrix.one_mul]
  rw [trace_mul_comm]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ magic magicᴴ,magic_cogram,Matrix.mul_one]

theorem trace_diag {L R : M4} (hl : Rotation4 L) (hr : Rotation4 R)
    (d : Fin 4 → ℂ) :
    trace ((L * diagonal d * R) * (L * diagonal d * R)ᵀ) =
    trace (diagonal d * diagonal d) := by
  rw [transpose_mul,transpose_mul,diagonal_transpose,← hl.real,← hr.real]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R Rᴴ,hr.un.right,Matrix.one_mul,trace_mul_comm]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ Lᴴ L,show Lᴴ * L = 1 from hl.un,Matrix.mul_one]

theorem trace_im (x y z : S1) :
    (trace (diagonal (signs x y z) * diagonal (signs x y z))).im =
    4 * (x.val ^ 2).im * (y.val ^ 2).im * (z.val ^ 2).im := by
  rw [diagonal_mul_diagonal,trace_diagonal,Fin.sum_univ_four]
  simp only [← pow_two,signs,Matrix.cons_val_zero,Matrix.cons_val_one,quad2,quad3,
    mul_pow,← map_pow,Complex.add_im,Complex.mul_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

theorem rot_mul {A B' : M4} (ha : Rotation4 A) (hb : Rotation4 B') :
    Rotation4 (A * B') := by
  refine ⟨ha.un.mul hb.un,?_,?_⟩
  · rw [conjTranspose_mul,transpose_mul,ha.real,hb.real]
  · rw [det_mul,ha.det,hb.det,mul_one]

theorem rot_adj {A : M4} (ha : Rotation4 A) : Rotation4 Aᴴ := by
  refine ⟨ha.un.adj,?_,?_⟩
  · rw [conjTranspose_conjTranspose,ha.real,transpose_transpose]
  · rw [ha.real,det_transpose,ha.det]

theorem cycle {M L R : M4} {x y z : S1} (hl : Rotation4 L) (hr : Rotation4 R)
    (he : M = L * diagonal (signs x y z) * R) :
    ∃ L' R' : M4, Rotation4 L' ∧ Rotation4 R' ∧ M = L' * diagonal (signs y z x) * R' := by
  refine ⟨_,_,rot_mul hl shift_rotation,rot_mul (rot_adj shift_rotation) hr,?_⟩
  rw [he,Matrix.mul_assoc L shift,← shift_signs]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc shift shiftᴴ,shift_rotation.un.right,Matrix.one_mul]

theorem cartan_real {K : Pair} (hk : K ∈ SU P)
    (ht : (trace (K * (J * Kᵀ * J))).im = 0) :
    ∃ (L R : M4) (x y z : S1), Rotation4 L ∧ Rotation4 R ∧
      toBell K = L * diagonal (signs x y z) * R ∧ (z.val ^ 2).im = 0 := by
  obtain ⟨L,R,d,hl,hr,hd,hd',he⟩ := real_cartan (toBell K) (bell_unit (uu hk))
    ((bell_det K).trans (cert.mp hk).2)
  obtain ⟨x,y,z,rfl⟩ := signed_circles d hd hd'
  rw [← trace_bell,he,trace_diag hl hr,trace_im,mul_eq_zero,mul_eq_zero,mul_eq_zero] at ht
  rcases ht with ((h|h)|h)|h
  · norm_num at h
  · obtain ⟨L',R',hl',hr',he'⟩ := cycle hl hr he
    exact ⟨_,_,y,z,x,hl',hr',he',h⟩
  · obtain ⟨L',R',hl',hr',he'⟩ := cycle hl hr he
    obtain ⟨L'',R'',hl'',hr'',he''⟩ := cycle hl' hr' he'
    exact ⟨_,_,z,x,y,hl'',hr'',he'',h⟩
  · exact ⟨_,_,x,y,z,hl,hr,he,h⟩

def spectrum (p q : ℂ) : Fin 4 → ℂ := ![q,p,conj p,conj q]

theorem factor_phase (x y z : S1) (hz : (z.val ^ 2).im = 0) :
    ∃ p q : ℂ, diagonal (signs x y z) = z.val • diagonal (spectrum p q) := by
  have h : z.val.im = 0 ∨ z.val.re = 0 := by
    have he : 2 * z.val.im * z.val.re = 0 := by
      rw [pow_two,Complex.mul_im] at hz
      linarith
    simpa using he
  rcases h with h|h
  · have hz' : conj z.val = z.val := by apply Complex.ext <;> simp [h]
    refine ⟨conj x.val * y.val,conj x.val * conj y.val,?_⟩
    ext i j
    by_cases he : i = j
    · subst j
      fin_cases i <;> simp [signs,spectrum,hz'] <;> ring
    · simp [diagonal_apply,he]
  · have hz' : conj z.val = -z.val := by apply Complex.ext <;> simp [h]
    refine ⟨conj x.val * y.val,-(conj x.val * conj y.val),?_⟩
    ext i j
    by_cases he : i = j
    · subst j
      fin_cases i <;> simp [signs,spectrum,hz'] <;> ring
    · simp [diagonal_apply,he]

end SU8.RightPlane
