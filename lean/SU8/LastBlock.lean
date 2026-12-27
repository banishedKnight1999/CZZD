import SU8.RightAxis
import SU8.FinalEdge
import SU8.SectorLayer
import SU8.RightBlock
import SU8.RightTilt
import SU8.LeftConjugate
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge SU8.Cartan SU8.Sectors
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.LastBlock

def split : P ≃ (B ⊕ B) where
  toFun x := if x.1=0 then .inl x.2 else .inr x.2
  invFun x := Sum.elim (Prod.mk 0) (Prod.mk 1) x
  left_inv := by rintro ⟨i,j⟩; fin_cases i <;> rfl
  right_inv := by intro x; cases x <;> rfl

theorem blk_det (X Y : M) : (blk X Y).det = X.det * Y.det := by
  apply det_ctrl_general _ _ _ split
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases k <;> simp [blk,pzero,pone,split]

def Z : D := pauliZ ⊗ₖ (1:M)

theorem intertwiner {W : D} (h : W*Z = Z*W) : ∃ X Y : M, W = blk X Y := by
  have hz : Z = diagonal (fun i : P => if i.1=0 then (1:ℂ) else -1) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases k <;>
      simp [Z,pauliZ,diagonal_apply,one_apply]
  rw [hz] at h
  have e (i k : B) (j l : B) := congrArg (fun X : D => X (i,j) (k,l)) h
  refine ⟨W.submatrix (Prod.mk 0) (Prod.mk 0),W.submatrix (Prod.mk 1) (Prod.mk 1),?_⟩
  ext ⟨i,j⟩ ⟨k,l⟩
  have he := e i k j l
  fin_cases i <;> fin_cases k <;>
    simp [blk,pzero,pone,mul_diagonal,diagonal_mul] at he ⊢
  · linear_combination (-1/2 : ℂ) * he
  · linear_combination (1/2 : ℂ) * he

theorem phases {X Y : M} (h : blk X Y ∈ SU P) :
    ∃ (u : Circle) (A B' : M), A ∈ SU B ∧ B' ∈ SU B ∧ X=u.val • A ∧ Y=conj u.val • B' := by
  obtain ⟨hx,hy⟩ := blk_unit (un_of_su h)
  have hd := (mem_specialUnitaryGroup_iff.mp h).2
  rw [blk_det] at hd
  obtain ⟨u,hu⟩ := Rotation.circle_root ⟨X.det,RightLayers.det_circle hx⟩
  change u.val*u.val=X.det at hu
  obtain ⟨A,ha,e⟩ := RightLayers.extract hx hu
  have hh : (flip u).val*(flip u).val=Y.det := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hd)
    rw [hd,← hu,mul_mul_mul_comm]
    change u.val*conj u.val*(u.val*conj u.val)=1
    rw [mul_comm u.val,conj_unit,one_mul]
  obtain ⟨B',hb,f⟩ := RightLayers.extract hy hh
  exact ⟨u,A,B',ha,hb,e,f⟩

theorem controlled {W : D} (h : W ∈ SU P) (hc : W*Z = Z*W) :
    ∃ (u c : Circle) (a b : M), a ∈ SU B ∧ b ∈ SU B ∧
      W = (rotZ u ⊗ₖ a) * zz2 c * ((1:M) ⊗ₖ b) := by
  obtain ⟨X,Y,rfl⟩ := intertwiner hc
  obtain ⟨u,A,B',ha,hb,rfl,rfl⟩ := phases h
  obtain ⟨a,b,c,he,hf,rfl,rfl⟩ := FinalEdge.fork ha hb
  refine ⟨u,c,a,b,he,hf,?_⟩
  rw [blk_z,blk_zz,blk_back,blk_mul,blk_mul,z_adjoint]
  simp only [Matrix.smul_mul]

def first (A : M) := A ⊗ₖ (1:M)

theorem f_mul (A B' : M) : first A * first B' = first (A*B') := by
  rw [first,first,first,← mul_kronecker_mul,Matrix.one_mul]
theorem f_adj (A : M) : (first A)ᴴ = first Aᴴ := by
  rw [first,tensor_adj,conjTranspose_one];rfl
theorem f_su {A : M} (ha : A ∈ SU B) : first A ∈ SU P := tensor_su ha (SU B).one_mem

theorem f_conj (A X : M) :
    first A * first X * (first A)ᴴ = first (A*X*Aᴴ) := by rw [f_adj,f_mul,f_mul]

theorem transport {W R L : D} (hw : Un W) (hr : Un R) (hl : Un L)
    (he : W * (R * Z * Rᴴ) * Wᴴ = L * Z * Lᴴ) :
    Lᴴ * W * R * Z = Z * (Lᴴ * W * R) := by
  have k : W * (R * Z * Rᴴ) = (L * Z * Lᴴ) * W := by
    rw [← he,Matrix.mul_assoc _ Wᴴ W,show Wᴴ * W = 1 from hw,Matrix.mul_one]
  have j := congrArg (fun X : D => Lᴴ * X * R) k
  simp only [← Matrix.mul_assoc,show Lᴴ * L = 1 from hl,Matrix.one_mul] at j
  rw [Matrix.mul_assoc _ Rᴴ,show Rᴴ * R = 1 from hr,Matrix.mul_one] at j
  simpa only [Matrix.mul_assoc] using j

theorem restore {W R L V : D} (hr : Un R) (hl : Un L) (he : Lᴴ * W * R = V) :
    W = L * V * Rᴴ := by
  rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,hl.right,Matrix.one_mul,
    Matrix.mul_assoc,hr.right,Matrix.mul_one]

theorem format {W : D} {R L : M} (hw : W ∈ SU P) (hr : R ∈ SU B) (hl : L ∈ SU B)
    (he : W * first (R*pauliZ*Rᴴ) * Wᴴ = first (L*pauliZ*Lᴴ)) :
    ∃ (u c : Circle) (a b : M), a ∈ SU B ∧ b ∈ SU B ∧
      W = ((L * rotZ u) ⊗ₖ a) * zz2 c * (Rᴴ ⊗ₖ b) := by
  have h₁ := f_su hr
  have h₂ := f_su hl
  rw [← f_conj,← f_conj] at he
  obtain ⟨u,c,a,b,ha,hb,h⟩ := controlled (su_mul (su_mul (su_adj h₂) hw) h₁)
    (transport (un_of_su hw) (un_of_su h₁) (un_of_su h₂) he)
  refine ⟨u,c,a,b,ha,hb,?_⟩
  rw [restore (un_of_su h₁) (un_of_su h₂) h,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ ((1:M) ⊗ₖ b), f_adj]
  simp only [first,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]


theorem rotation {R : M} (hr : Un R) {c s : ℝ} (h : c^2+s^2=1) :
    ∃ x : Circle, Rᴴ * RightTilt.turn c s (R*pauliZ*Rᴴ) =
      (rotZ x * rotZ x)*Rᴴ := by
  let u : Circle := ⟨(c:ℂ)+s*Complex.I,AxisPlane.realCircle _ _ h⟩
  obtain ⟨x,hx⟩ := z_square u
  have e := RightTilt.cov_turn hr.adj c s pauliZ
  rw [RightLayers.cov,RightLayers.cov,conjTranspose_conjTranspose] at e
  have f : rotZ u = RightTilt.turn c s pauliZ := by rw [RightTilt.z_formula];simp [u]
  refine ⟨x,?_⟩
  rw [hx,f,← e,← Matrix.mul_assoc,← Matrix.mul_assoc,show Rᴴ * R = 1 from hr,Matrix.one_mul]

theorem pair_word {L R a b T : M} (hr : R ∈ SU B) (hb : b ∈ SU B)
    {x : Circle} (ht : Rᴴ * T = (rotZ x * rotZ x) * Rᴴ) (c : Circle) :
    ∃ n : RightLayers.Layer, n.y=oneC ∧
      (L ⊗ₖ a) * zz2 c * (Rᴴ ⊗ₖ b) * first T = ((L * rotZ x) ⊗ₖ a) * n.pos ∧
      (L ⊗ₖ a) * zz2 c * (Rᴴ ⊗ₖ b) = ((L * rotZ x) ⊗ₖ a) * n.neg := by
  let n : RightLayers.Layer := ⟨Rᴴ,b,su_adj hr,hb,x,oneC,c⟩
  have h0 : flip oneC = oneC := Subtype.ext (by simp [Reconstruct.flip,oneC])
  refine ⟨n,rfl,?_,?_⟩
  · change _ = _ * ((rotZ x ⊗ₖ rotZ oneC) * zz2 c * (Rᴴ ⊗ₖ b))
    have k : ((L * rotZ x) ⊗ₖ a) = (L ⊗ₖ a) * (rotZ x ⊗ₖ rotZ oneC) := by
      rw [← mul_kronecker_mul,rotZ_one,Matrix.mul_one]
    rw [k,RightLayers.zz_comm,Matrix.mul_assoc (L ⊗ₖ a) (rotZ x ⊗ₖ rotZ oneC),
      ← Matrix.mul_assoc (rotZ x ⊗ₖ rotZ oneC),← Matrix.mul_assoc (rotZ x ⊗ₖ rotZ oneC),
      RightLayers.zz_comm]
    simp only [first,rotZ_one,Matrix.mul_assoc,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one,ht]
  · simp only [n,RightLayers.Layer.neg,h0,rotZ_one,← Matrix.mul_assoc,
      ← mul_kronecker_mul,Matrix.mul_one,Matrix.mul_assoc L (rotZ x),rotZ_cancel]


open RightPlane
theorem third {W : D} {a b : M} (hw : W ∈ SU P) (ha : Axis a) (hb : Axis b)
    (he : W * first b * Wᴴ = first a) {c s : ℝ} (hc : c^2+s^2=1) :
    ∃ (n : RightLayers.Layer) (X Y : M), n.y=oneC ∧ X ∈ SU B ∧ Y ∈ SU B ∧
      W * first (RightTilt.turn c s b) = (X ⊗ₖ Y) * n.pos ∧ W = (X ⊗ₖ Y) * n.neg := by
  obtain ⟨L,hl,rfl⟩ := axis_basis ha
  obtain ⟨R,hr,rfl⟩ := axis_basis hb
  obtain ⟨u,z,A,B',h₀,h₁,e⟩ := format hw hr hl he
  obtain ⟨x,hx⟩ := rotation (un_of_su hr) hc
  obtain ⟨n,hn,hp,hm⟩ := pair_word (L:=L * rotZ u) (a:=A) hr h₁ hx z
  exact ⟨n,_,A,hn,su_mul (su_mul hl (su_z u)) (su_z x),h₀,by rw [e,hp],e.trans hm⟩

theorem f_unit {b : M} (hb : Axis b) : Un (first b) := by
  obtain ⟨R,hr,rfl⟩ := axis_basis hb
  have hu := un_of_su hr
  have hz : Un pauliZ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliZ,Matrix.mul_apply,Fin.sum_univ_two]
  exact tensor_unit ((hu.mul hz).mul hu.adj) (by simp [Un])

end SU8.LastBlock
