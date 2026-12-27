import SU8.RightBasis

open Matrix SU8.Word SU8.Cartan SU8.Junction SU8.Fiber SU8.RightLayers SU8.Selection SU8.Marker
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.RightAlignment
set_option maxHeartbeats 1200000

def xr (x y z : S1) : Col :=
  ![x.val.re*y.val.re*z.val.re,-x.val.re*y.val.im*z.val.im,
    -y.val.re*z.val.im*x.val.im,-z.val.re*x.val.im*y.val.im]

def yi (x y z : S1) : Col :=
  ![x.val.im*y.val.im*z.val.im,-x.val.im*y.val.re*z.val.re,
    -y.val.im*z.val.re*x.val.re,-z.val.im*x.val.re*y.val.re]

def coeff (X Y : Col) (i : Fin 4) : ℂ := (X i : ℂ)+(Y i : ℂ)*Complex.I

theorem phase_common (x y z : S1) :
    ∃ κ, ∀ i, 2*xr x y z i*yi x y z i = κ := by
  refine ⟨2*x.val.re*y.val.re*z.val.re*x.val.im*y.val.im*z.val.im,fun i => ?_⟩
  fin_cases i <;> simp [xr,yi] <;> ring

theorem frame_tensor (S : Single) (i : Fin 4)
    (h : (S ⊗ₖ S) * base = base * diagonal (signAxis i)) :
    ((Complex.I • S) ⊗ₖ (Complex.I • S)) * magic = -(magic * diagonal (signAxis i)) := by
  have e : (Complex.I • S) ⊗ₖ (Complex.I • S) = -(S ⊗ₖ S) := by
    ext a b
    simp only [kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,Matrix.neg_apply]
    rw [mul_mul_mul_comm,Complex.I_mul_I,neg_one_mul]
  rw [e,Matrix.neg_mul,magic,Matrix.mul_smul,Matrix.smul_mul,h]

theorem expansion (x y z : S1) : central x y z =
    ∑ i, coeff (xr x y z) (yi x y z) i • (eqt i ⊗ₖ eqt i) := by
  let c := coeff (xr x y z) (yi x y z)
  have he (A B C : M4) :
      c 0 • magic + c 1 • -(magic*A) + c 2 • -(magic*B) + c 3 • -(magic*C) =
      magic * (c 0 • (1:M4) + c 1 • (-A) + c 2 • (-B) + c 3 • (-C)) := by
    simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_neg,Matrix.mul_one]
  have hd : diagonal (signs x y z) = c 0 • (1:M4) + c 1 • (-diagonal (signAxis 1)) +
      c 2 • (-diagonal (signAxis 2)) + c 3 • (-diagonal (signAxis 3)) := by
    ext i j
    by_cases h : i=j
    · subst j; fin_cases i <;> apply Complex.ext <;>
        simp +decide [c,signs,xr,yi,coeff,signAxis,quad2,quad3] <;> ring
    · simp [h,Matrix.one_apply]
  have ha : (∑ i, c i • (eqt i ⊗ₖ eqt i)) * magic = magic * diagonal (signs x y z) := by
    rw [Fin.sum_univ_four]
    change (c 0 • ((1:Single) ⊗ₖ (1:Single)) +
      c 1 • ((Complex.I • pauliX) ⊗ₖ (Complex.I • pauliX)) +
      c 2 • ((Complex.I • pauliY) ⊗ₖ (Complex.I • pauliY)) +
      c 3 • ((Complex.I • pauliZ) ⊗ₖ (Complex.I • pauliZ))) * magic = _
    simp only [Matrix.add_mul,Matrix.smul_mul,one_kronecker_one,Matrix.one_mul]
    rw [frame_tensor _ _ pauli_frame.1,frame_tensor _ _ pauli_frame.2.1,
      frame_tensor _ _ pauli_frame.2.2,he,hd]
  rw [← central_exact,toPair,← ha,Matrix.mul_assoc,magic_cogram,Matrix.mul_one]

def raw (s w X Y : Col) : Single :=
  ∑ i, (coeff X Y i * ((s i:ℂ)+(w i:ℂ)*Complex.I)) • eqt i

theorem block_quaternion (X Y : Col) :
    block X Y = ∑ i, coeff X Y i • eqt i := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [block,quatW,quat,spin,Fin.sum_univ_four,coeff,eqt,pauliX,pauliY,pauliZ,
      Matrix.one_apply,Complex.star_def] <;> ring

theorem raw_rot (s w X Y : Col) (a b : ℝ) (h : a^2+b^2 = 1) :
    raw s w X Y = ((a:ℂ)+(b:ℂ)*Complex.I) •
      block (colX s w (ru X Y a b) (rd X Y a b)) (colY s w (ru X Y a b) (rd X Y a b)) := by
  rw [raw,block_quaternion,Finset.smul_sum]
  apply Finset.sum_congr rfl;intro i _
  rw [smul_smul]
  congr 1
  apply Complex.ext <;>
    simp [coeff,ru,rd,colX,colY]
  · linear_combination (-X i*s i+Y i*w i)*h
  · linear_combination (-X i*w i-Y i*s i)*h

def family (s : Col) (R L M : Single) (x y z : S1) : Pair :=
  ((Rᴴ*rowQ s) ⊗ₖ L) * central x y z * (R ⊗ₖ M)

theorem gather {s w : Col} {R L M A : Single} (hR : R ∈ SU B)
    (k : B) (h : ∀ i, cov A (rowQ s * eqt i) k k = (s i:ℂ)+(w i:ℂ)*Complex.I)
    (x y z : S1) :
    (((Rᴴ*A)ᴴ ⊗ₖ (1:Single)) * family s R L M x y z * ((Rᴴ*A) ⊗ₖ (1:Single))).submatrix
      (Prod.mk k) (Prod.mk k) = L * raw s w (xr x y z) (yi x y z) * M := by
  have ht : (Rᴴ*A)ᴴ * (Rᴴ*rowQ s) = Aᴴ * rowQ s := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc R,
      (uu hR).right,Matrix.one_mul]
  have hu : R * (Rᴴ*A) = A := by rw [← Matrix.mul_assoc,(uu hR).right,Matrix.one_mul]
  rw [family,← Matrix.mul_assoc,← Matrix.mul_assoc,← mul_kronecker_mul,ht,Matrix.one_mul,
    Matrix.mul_assoc,← mul_kronecker_mul,hu,Matrix.mul_one,expansion,raw]
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,← mul_kronecker_mul]
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    kroneckerMap_apply]
  apply Finset.sum_congr rfl;intro l _
  rw [Matrix.mul_assoc Aᴴ,show Aᴴ * (rowQ s * eqt l) * A = cov A (rowQ s * eqt l) from rfl]
  rw [h];ring

end SU8.RightAlignment
