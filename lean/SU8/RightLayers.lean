import SU8.RightDef
import SU8.CenterBridge
import SU8.QuatLift

/-! The regular right branch of §9, in moving spectator coordinates. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.RightLayers

structure Layer where
  a : Single
  b : Single
  ha : a ∈ SU B
  hb : b ∈ SU B
  x : Circle
  y : Circle
  z : Circle

def Layer.pos (l : Layer) : Pair :=
  (rotZ l.x ⊗ₖ rotZ l.y) * zz2 l.z * (l.a ⊗ₖ l.b)
def Layer.neg (l : Layer) : Pair :=
  (rotZ (flip l.x) ⊗ₖ rotZ (flip l.y)) * zz2 l.z * (l.a ⊗ₖ l.b)

def blk (K : Pair) (i j : B) : Single := K.submatrix (Prod.mk i) (Prod.mk j)
def cov (V X : Single) := Vᴴ * X * V
def Sc (X : Single) := ∃ c : ℂ, X = c • (1:Single)

theorem uu {n : Type} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (h : U ∈ SU n) : Un U := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose] at h
  exact h.1

theorem adj {n : Type} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (h : U ∈ SU n) : Uᴴ ∈ SU n := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose]
  refine ⟨(uu h).adj, ?_⟩
  rw [det_conjTranspose,(mem_specialUnitaryGroup_iff.mp h).2,star_one]

theorem zu (z : Circle) : rotZ z ∈ SU B := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose]
  refine ⟨z_unit _,?_⟩
  simp [rotZ,det_diagonal,Fin.prod_univ_two,pick,Complex.star_def,
    mul_comm _ (conj z.val),conj_unit]

theorem su_cov {V X : Single} (hv : V ∈ SU B) (hx : X ∈ SU B) :
    cov V X ∈ SU B := (SU B).mul_mem ((SU B).mul_mem (adj hv) hx) hv

theorem cov_trace {V : Single} (hv : Un V) (X : Single) : (cov V X).trace = X.trace := by
  rw [cov,trace_mul_comm,← Matrix.mul_assoc,hv.right,Matrix.one_mul]

theorem cov_det {V : Single} (hv : Un V) (X : Single) : (cov V X).det = X.det := by
  rw [cov,det_mul,det_mul,mul_right_comm,← det_mul,show Vᴴ * V = 1 from hv,det_one,one_mul]

theorem cov_h {X V : Single} (hx : Xᴴ = X) : (cov V X)ᴴ = cov V X := by
  rw [cov,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hx,Matrix.mul_assoc]

theorem cov_mul {V : Single} (hv : Un V) (X Y : Single) :
    cov V (X * Y) = cov V X * cov V Y := by
  simp only [cov,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V Vᴴ,hv.right,Matrix.one_mul]

theorem cov_cov {X V W : Single} : cov (V*W) X = cov W (cov V X) := by
  simp only [cov,conjTranspose_mul,Matrix.mul_assoc]

theorem uncov {V : Single} (hv : Un V) (X : Single) : cov Vᴴ (cov V X) = X := by
  rw [← cov_cov,hv.right,cov,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

theorem cov_neq {V X Y : Single} (hv : Un V) (h : X ≠ Y) : cov V X ≠ cov V Y := by
  intro e
  exact h (by rw [← uncov hv X,← uncov hv Y,e])

theorem cov_sc {V X : Single} (hv : Un V) (h : Sc X) : Sc (cov V X) := by
  obtain ⟨c,rfl⟩ := h
  exact ⟨c,by rw [cov,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,show Vᴴ*V=1 from hv]⟩

theorem det_circle {V : Single} (hv : Un V) : ‖V.det‖ = 1 := by
  have e := congrArg Matrix.det (show Vᴴ*V=1 from hv)
  rw [det_mul,det_conjTranspose,det_one,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    ← Complex.sq_norm] at e
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by exact_mod_cast e.trans (by simp : (1:ℂ) = ↑((1:ℝ)^2)))

theorem extract {V : Single} (hv : Un V) {z : Circle} (hz : z.val*z.val = V.det) :
    ∃ A : Single, A ∈ SU B ∧ V = z.val • A := by
  refine ⟨conj z.val • V,?_,by rw [smul_smul,mul_comm,conj_unit,one_smul]⟩
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose]
  constructor
  · rw [conjTranspose_smul,Complex.star_def,starRingEnd_self_apply,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,mul_comm,conj_unit,one_smul]
    exact hv
  · rw [det_smul,← hz,show Fintype.card B = 2 from rfl,← pow_two,← mul_pow,conj_unit,one_pow]

theorem herm_diag {X : Single} (hx : Xᴴ = X) :
    ∃ V : Single, V ∈ SU B ∧ ∃ e : B → ℂ, cov V X = diagonal e := by
  have h : X.IsHermitian := hx
  let W : Single := h.eigenvectorUnitary
  have hw : Un W := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.2
  obtain ⟨z,hz⟩ := Rotation.circle_root ⟨W.det,det_circle hw⟩
  obtain ⟨V,hv,he⟩ := extract hw (z:=z) hz
  have hd : cov W X = diagonal (fun i => (h.eigenvalues i:ℂ)) :=
    h.star_mul_self_mul_eq_diagonal
  rw [he,cov,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Complex.star_def,conj_unit,one_smul] at hd
  exact ⟨V,hv,_,hd⟩

end SU8.RightLayers
