import SU8.RightConj
import SU8.LeftConjugate
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.RightLayers

open SU8.LeftBorder

def dual (U : Pair) := J * Uᵀ * J

theorem j_squared : J*J = 1 := by
  have hj : Jᴴ = J := by
    have hy : pauliYᴴ = pauliY := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY,Complex.star_def]
    rw [J,tensor_adj,hy]
  simpa only [Un,hj] using uu jSU

theorem dual_mul (U V : Pair) : dual (U*V) = dual V * dual U := by
  simp only [dual,transpose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J J,j_squared,Matrix.one_mul]

theorem dual_local {U V : Single} (hu : U ∈ SU B) (hv : V ∈ SU B) :
    dual (U ⊗ₖ V) = (U ⊗ₖ V)ᴴ := by
  rw [dual,spin_dual_pair hu hv,Matrix.mul_assoc,j_squared,Matrix.mul_one]

theorem dual_zz (c : Circle) : dual (zz2 c) = zz2 c := by
  have ht : (zz2 c)ᵀ = zz2 c := diagonal_transpose _
  rw [dual,ht,LeftBorder.zz_comm,Matrix.mul_assoc,j_squared,Matrix.mul_one]

theorem control_basis {q A : Single} {c : Circle} (ha : A ∈ SU B)
    (hq : cov A q = rotZ c * rotZ c) :
    (A ⊗ₖ (1:Single)) * zz2 c * zz2 c * (Aᴴ ⊗ₖ (1:Single)) = control q := by
  have h : A * (rotZ c * rotZ c) * Aᴴ = q := by
    rw [← hq,cov,← Matrix.mul_assoc,← Matrix.mul_assoc,(uu ha).right,Matrix.one_mul,
      Matrix.mul_assoc,(uu ha).right,Matrix.mul_one]
  have h' := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose] at h'
  rw [s_zz,← s_same,← s_same,mult,mult,mult,Matrix.mul_assoc A,
    h,Matrix.mul_assoc A,Matrix.mul_assoc A,h',control]


def adjust (A : Single) (a b c : Circle) :=
  (rotZ (flip a) ⊗ₖ rotZ (flip b)) * zz2 c * (Aᴴ ⊗ₖ (1:Single))

theorem dual_adjust {A q : Single} (ha : A ∈ SU B) (a b c : Circle)
    (hq : cov A q = rotZ c * rotZ c) :
    dual (adjust A a b c) * adjust A a b c = control q := by
  have hn := uu (tensor_su (zu (flip a)) (zu (flip b)))
  unfold Un at hn
  rw [adjust,dual_mul,dual_mul,dual_local (adj ha) (SU B).one_mem,dual_zz,
    dual_local (zu _) (zu _),tensor_adj Aᴴ,conjTranspose_conjTranspose,conjTranspose_one,
    ← control_basis ha hq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rotZ (flip a) ⊗ₖ rotZ (flip b))ᴴ,hn,Matrix.one_mul]

theorem trace_pull (D Y : Pair) :
    trace (D * Y * dual (D * Y)) = trace ((dual D * D) * (Y * dual Y)) := by
  rw [dual_mul,← Matrix.mul_assoc,trace_mul_comm]
  all_goals simp only [Matrix.mul_assoc]

def outer (l : Layer) (L : Single) (S : Pair) :=
  ((1:Single) ⊗ₖ Lᴴ) * (l.neg * Sᴴ)

theorem second_spin {A L q : Single} (ha : A ∈ SU B) (hl : L ∈ SU B)
    (l : Layer) (a b c : Circle) (S : Pair)
    (hq : cov A q = rotZ c * rotZ c)
    (he : test (outer l L S * dual (outer l L S)) q = 0) :
    let k := second A L ha hl a b c
    let W := S * (k.neg*l.neg)ᴴ
    (trace (Wᴴ * dual Wᴴ)).im = 0 := by
  have e : Aᴴ ⊗ₖ Lᴴ = (Aᴴ ⊗ₖ (1:Single)) * ((1:Single) ⊗ₖ Lᴴ) := by
    rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have h : (S * ((second A L ha hl a b c).neg * l.neg)ᴴ)ᴴ =
      adjust A a b c * outer l L S := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [second,Layer.neg,adjust,outer,e,Matrix.mul_assoc]
  dsimp only
  rw [h,trace_pull,dual_adjust ha a b c hq]
  exact he


/-- Equations (9.1) through (9.7). All local changes of basis are
included in the two right layers. The third-wire phases have opposite
signs in the two branches of each layer, including at coincident spectra. -/
theorem right_raw {R S : Pair} (hr : R ∈ SU P) (hs : S ∈ SU P)
    (hg : RightAlignment.good (Rᴴ*S)) :
    ∃ (l k : Layer) (U W : Pair) (Q : Single),
      U ∈ SU P ∧ W ∈ SU P ∧ Q ∈ SU B ∧ Q.trace = 0 ∧
      Uᴴ*W = Q ⊗ₖ (1:Single) ∧ (trace (Wᴴ * (J * (Wᴴ)ᵀ * J))).im = 0 ∧
      U * (k.pos*l.pos) = R ∧ W * (k.neg*l.neg) = S := by
  obtain ⟨l,L,w,X,Y,hl,hx,hy,ht,he⟩ := balanced ((SU P).mul_mem (adj hr) hs) hg
  obtain ⟨q,hq,h1,h2⟩ := choose_q hx hy ht (outer l L S * dual (outer l L S))
  obtain ⟨A,T,c,ha,ht,h3,h4⟩ := prep_half hy hq h1 w
  obtain ⟨a,b,Q,hq',ht',h5⟩ := set_phase ht w
  let k := second A L ha hl a b c
  let U := R * (k.pos*l.pos)ᴴ
  let W := S * (k.neg*l.neg)ᴴ
  have hp := (SU P).mul_mem (lp k) (lp l)
  have hm := (SU P).mul_mem (ln k) (ln l)
  refine ⟨l,k,U,W,Q,(SU P).mul_mem hr (adj hp),(SU P).mul_mem hs (adj hm),hq',ht',?_,
    second_spin ha hl l a b c S h3 h2,?_,?_⟩
  · have h6 := second_rel ha hl l a b c (Rᴴ*S)
    dsimp only at h6
    rw [he,h4,h5] at h6
    rw [← h6]
    simp only [U,W,k,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  · unfold U;rw [Matrix.mul_assoc,
      show (k.pos*l.pos)ᴴ*(k.pos*l.pos) = 1 from uu hp,Matrix.mul_one]
  · unfold W;rw [Matrix.mul_assoc,
      show (k.neg*l.neg)ᴴ*(k.neg*l.neg) = 1 from uu hm,Matrix.mul_one]

end SU8.RightLayers
