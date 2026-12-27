import SU8.LeftBorder
import SU8.AxisPlane

/-! # Exact boundary choice in a prescribed meridian
Fix the second horizontal axis first. The determinant of two real
homogeneous circle equations is linear in the first horizontal axis.
This includes the case of two zero imaginary parts. -/
open Matrix SU8.Fiber SU8.Selection SU8.Word SU8.Cartan
open SU8.Reconstruct SU8.CenterBridge SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.LeftBorder

theorem pair_circle (a b c d : ℝ) (hd : a*d=b*c) :
    ∃ z : Circle, a*(z.val*z.val).re + b*(z.val*z.val).im = 0 ∧
      c*(z.val*z.val).re + d*(z.val*z.val).im = 0 := by
  suffices ∃ x y : ℝ, x^2+y^2=1 ∧ a*x+b*y=0 ∧ c*x+d*y=0 by
    obtain ⟨x,y,hx,ha,hc⟩ := this
    obtain ⟨w,hr,hi⟩ := circle_of_sq x y hx
    obtain ⟨z,h⟩ := Rotation.circle_root w
    exact ⟨z,by rw [h,hr,hi,ha],by rw [h,hr,hi,hc]⟩
  by_cases ha : a = 0
  · by_cases hc : c = 0
    · exact ⟨1,0,by norm_num,by simp [ha],by simp [hc]⟩
    · obtain ⟨x,y,h,e⟩ := Junction.circle_choice c d
      refine ⟨x,y,h,?_,e⟩
      apply mul_left_cancel₀ hc
      linear_combination a*e - y*hd
  · obtain ⟨x,y,h,e⟩ := Junction.circle_choice a b
    refine ⟨x,y,h,e,?_⟩
    apply mul_left_cancel₀ ha
    linear_combination c*e + y*hd

def eqn (w : ℂ) (p z : Circle) :=
  w.im * (z.val*z.val).re + w.re * p.val.re * (z.val*z.val).im = 0

theorem choose_horizontal (x y : ℂ) (v : Circle) :
    ∃ u z : Circle, eqn x (times u v) z ∧ eqn y (times u (flip v)) z := by
  obtain ⟨a,b,h,e⟩ := Junction.circle_choice
    ((x.im*y.re - x.re*y.im) * v.val.re) ((x.im*y.re + x.re*y.im) * v.val.im)
  obtain ⟨u,hr,hi⟩ := circle_of_sq a b h
  refine ⟨u,pair_circle _ _ _ _ ?_⟩
  simp only [times,Reconstruct.flip,Complex.mul_re,Complex.conj_re,Complex.conj_im,hr,hi]
  linarith

def bare (p : ℂ) : Single := !![0,conj p;p,0]

/-- A single two by two block of the adjoint boundary rotation. -/
def undo (p z : Circle) : Single :=
  !![(z.val.re:ℂ), -((z.val.im:ℂ)*Complex.I)*conj p.val;
     -((z.val.im:ℂ)*Complex.I)*p.val,(z.val.re:ℂ)]

theorem block_solve {x : ℂ} {p z : Circle} (he : eqn x p z) :
    ∃ w : ℂ, undo p z * plain x * undo p z = bare w := by
  have hp := congrArg Complex.re (conj_unit p)
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.one_re,neg_mul,
    sub_neg_eq_add] at hp
  simp only [eqn,Complex.mul_re,Complex.mul_im] at he
  refine ⟨(undo p z * plain x * undo p z) 1 0,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [undo,plain,bare,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;>
    first | ring1 | linear_combination he - x.im*z.val.im^2 * hp

def eGate (u v z : Circle) : Pair :=
  (z.val.re:ℂ) • (1:Pair) + ((z.val.im:ℂ)*Complex.I) • (eqAxis u ⊗ₖ eqAxis v)

theorem eGate_adj (u v z : Circle) :
    (eGate u v z)ᴴ = parity (undo (times u v) z) (undo (times u (flip v)) z) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [eGate,parity,undo,eqAxis,times,Reconstruct.flip,Matrix.one_apply,kroneckerMap_apply,
      Complex.star_def] <;> first | ring1 | (intro h; exfalso; revert h; decide)

theorem split_axis (u v : Circle) :
    eqAxis u ⊗ₖ eqAxis v = parity (bare (u.val*v.val)) (bare (u.val*conj v.val)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [eqAxis,bare,parity,kroneckerMap_apply]

theorem split_bare {w r : ℂ} (hu : Un (parity (bare w) (bare r))) :
    ∃ p q : Circle, parity (bare w) (bare r) = eqAxis p ⊗ₖ eqAxis q := by
  have h (j : B) := congrArg (fun A : Pair => A (0,j) (0,j))
    (show (parity (bare w) (bare r))ᴴ * parity (bare w) (bare r) = 1 from hu)
  have hw := h 0
  have hr := h 1
  simp [parity,bare,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    Complex.star_def] at hw hr
  have norm1 (t : ℂ) (e : conj t * t = 1) : ‖t‖ = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm] at e
    have e' : ‖t‖ ^ 2 = 1 := by exact_mod_cast e
    nlinarith [norm_nonneg t]
  obtain ⟨p,q,hp,hq⟩ := two_phases ⟨w,norm1 w hw⟩ ⟨r,norm1 r hr⟩
  exact ⟨p,q,by rw [split_axis,hp,hq]⟩

theorem implement {A B' : Single} {u v ξ η r t : Circle}
    (ha : A ∈ SU B) (hb : B' ∈ SU B)
    (hu : A * eqAxis u * Aᴴ = basis ξ r * pauliZ * (basis ξ r)ᴴ)
    (hv : B' * eqAxis v * B'ᴴ = basis η t * pauliZ * (basis η t)ᴴ) (z : Circle) :
    twist ξ η r t z = (A ⊗ₖ B') * eGate u v z * (A ⊗ₖ B')ᴴ := by
  have hab := (cert.mp (tensor_su ha hb)).1
  rw [twist,zz_spin,interaction,eGate,mul_add,mul_add,add_mul,add_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.mul_one,(twoBasis_unit _ _ _ _).right,hab.right]
  rw [twoBasis,tensor_adj,tensor_adj,← mul_kronecker_mul,← mul_kronecker_mul,
    ← mul_kronecker_mul,← mul_kronecker_mul,hu,hv]

theorem sandwich (A E K : Pair) (ha : Un A) :
    (A * E * Aᴴ)ᴴ * (A * K * Aᴴ) * (A * E * Aᴴ)ᴴ = A * (Eᴴ * K * Eᴴ) * Aᴴ := by
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Aᴴ A,show Aᴴ*A=1 from ha,Matrix.one_mul,
      ← Matrix.mul_assoc Aᴴ A,show Aᴴ*A=1 from ha,Matrix.one_mul]

theorem recover_unit {A X : Pair} (ha : Un A) (hu : Un (A * X * Aᴴ)) : Un X := by
  have hh := (ha.adj.mul hu).mul ha
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,show Aᴴ*A=1 from ha,
    Matrix.one_mul,Matrix.mul_assoc,show Aᴴ*A=1 from ha,Matrix.mul_one] at hh
  exact hh

/-- For each prescribed meridian, the boundary reduces the matrix to
a local conjugate of a pure tensor of two horizontal axes. -/
theorem meridian {K : Pair} (hu : K ∈ SU P) (hs : K = J * Kᵀ * J)
    (ht : K.trace.re = 0) (η : Circle) :
    ∃ (ξ r t a p q : Circle) (A B' : Single), A ∈ SU B ∧ B' ∈ SU B ∧
    (twist ξ η r t a)ᴴ * K * (twist ξ η r t a)ᴴ =
    (A * eqAxis p * Aᴴ) ⊗ₖ (B' * eqAxis q * B'ᴴ) := by
  obtain ⟨A,B',x,y,ha,hb,hk⟩ := local_parity hu hs ht
  obtain ⟨v,t,hv⟩ := fixed hb η
  obtain ⟨u,a,hx,hy⟩ := choose_horizontal x y v
  obtain ⟨ξ,r,hr⟩ := free ha u
  obtain ⟨w,hw⟩ := block_solve hx
  obtain ⟨l,hl⟩ := block_solve hy
  have he : (twist ξ η r t a)ᴴ * K * (twist ξ η r t a)ᴴ =
      (A ⊗ₖ B') * parity (bare w) (bare l) * (A ⊗ₖ B')ᴴ := by
    rw [hk,implement ha hb hr hv,sandwich _ _ _ (cert.mp (tensor_su ha hb)).1,
      eGate_adj,parity_mul,parity_mul,hw,hl]
  have h := (twist_unit ξ η r t a).adj
  have h' := (h.mul (cert.mp hu).1).mul h
  rw [he] at h'
  obtain ⟨p,q,hp⟩ := split_bare (recover_unit (cert.mp (tensor_su ha hb)).1 h')
  refine ⟨ξ,r,t,a,p,q,A,B',ha,hb,?_⟩
  rw [he,hp,tensor_adj,← mul_kronecker_mul,← mul_kronecker_mul]

end SU8.LeftBorder
