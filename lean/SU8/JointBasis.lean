import SU8.RealBasis

/-! Joint spectrum of a symmetric unitary, sorted first by real
part and then by imaginary part. The projection rule and last sign
fix a unique real basis in every joint eigenspace. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.OrderedBasis
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

open SU8.Cartan SU8.Circuit
variable {H T U : M4} {c : Vec}
def RealSymmetricSolve (H : M4) := Hᵀ = H ∧ Un H

def Joint (H : M4) (x : Vec × M4) :=
  Monotone (complexKey ∘ x.1) ∧ (x.2)ᴴ = (x.2)ᵀ ∧ Shows H x.1 x.2

theorem permute (h : Shows H c T) (s : Equiv.Perm I4) :
    Shows H (c ∘ s) (T.submatrix id s) := by
  constructor
  · rw [Un,conjTranspose_submatrix]
    change Tᴴ.submatrix s (Equiv.refl I4) * T.submatrix (Equiv.refl I4) s = 1
    rw [submatrix_mul_equiv,show Tᴴ*T=1 from h.1,submatrix_one_equiv]
  ext i j
  have e := congrFun (congrFun h.2 i) (s j)
  rw [mul_diagonal] at e ⊢
  exact e

theorem joint_exists (h : RealSymmetricSolve H) : ∃ x, Joint H x := by
  obtain ⟨O,d,a,b,c⟩ := joint_complex h.1 h.2
  let s := Tuple.sort (complexKey ∘ d)
  refine ⟨(d ∘ s,O.submatrix id s),Tuple.monotone_sort (complexKey ∘ d),?_,permute ⟨a,c⟩ s⟩
  rw [conjTranspose_submatrix,transpose_submatrix,b]

def refineJoint (x : Vec × M4) := (x.1,orient (ordered x.2 x.1))

theorem joint_independent {x y : Vec × M4} (a : Joint H x) (b : Joint H y) :
    refineJoint x = refineJoint y := by
  have h : x.1 = y.1 :=
    funext fun i => complexKey_injective (congrFun (Shows.sorted complexKey a.1 b.1
      a.2.2 b.2.2) i)
  have t := a.2.2
  rw [h] at t
  rw [refineJoint,refineJoint,h,canonical t b.2.2]

def solved (H : M4) (h : RealSymmetricSolve H) := refineJoint (joint_exists h).choose

theorem solved_eq (h : RealSymmetricSolve H) {x : Vec × M4} (t : Joint H x) :
    solved H h = refineJoint x := joint_independent (joint_exists h).choose_spec t

theorem solved_ok (h : RealSymmetricSolve H) :
    Joint H (solved H h) ∧ Rotation4 (solved H h).2 := by
  obtain ⟨x,t⟩ := joint_exists h
  rw [solved_eq h t]
  have r := columns_real t.2.1 x.1 4
  have u := t.2.2.columns 4
  have e := orientation u.1 r
  exact ⟨⟨t.1,e.real,orient_shows u r⟩,e⟩

theorem joint_parts {x : Vec × M4} (h : Joint H x) :
    re H * re x.2 = re x.2 * diagonal (fun i => (x.1 i).re) ∧
      im H * re x.2 = re x.2 * diagonal (fun i => (x.1 i).im) := by
  have k (i j : I4) : (x.2 i j).im = 0 := by
    have e := congrArg Complex.im (entry_real h.2.1 i j)
    rw [Complex.conj_im] at e
    linarith
  constructor <;> ext i j
  · have e := congrArg Complex.re (congrFun (congrFun h.2.2.2 i) j)
    rw [mul_diagonal] at e ⊢
    simpa only [re,Matrix.mul_apply,Complex.re_sum,Complex.mul_re,k,zero_mul,
      mul_zero,sub_zero] using e
  have e := congrArg Complex.im (congrFun (congrFun h.2.2.2 i) j)
  rw [mul_diagonal] at e ⊢
  simpa only [re,im,Matrix.mul_apply,Complex.im_sum,Complex.mul_im,k,zero_mul,
    mul_zero,zero_add,add_zero] using e

end SU8.OrderedBasis
