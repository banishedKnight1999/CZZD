import SU8.Sectors
open Matrix SU8.Fiber SU8.Marker SU8.Word SU8.Reconstruct SU8.CenterBridge
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.ExteriorPhase

theorem unit_det {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    (hu : Un X) : ‖X.det‖ = 1 := by
  have h := congrArg (fun Y : Matrix n n ℂ => ‖Y.det‖) (show Xᴴ * X = 1 from hu)
  simp only [det_mul,det_conjTranspose,norm_mul,norm_star,det_one,norm_one] at h
  nlinarith [norm_nonneg X.det]

theorem fourth {X : M4} (hu : Un X) : ∃ a : Circle, a.val^4 = X.det := by
  obtain ⟨v,hv⟩ := Rotation.circle_root ⟨X.det,unit_det hu⟩
  obtain ⟨u,hu'⟩ := Rotation.circle_root v
  exact ⟨u,by rw [show u.val^4=u.val*u.val*(u.val*u.val) by ring,hu',hv]⟩

theorem strip {X : M4} (hu : Un X) (a : Circle) (ha : a.val^4 = X.det) :
    ∃ A : M4, pairGate A ∈ SU P ∧ X = a.val • A := by
  let A := conj a.val • X
  have h : a.val * conj a.val = 1 := (mul_comm _ _).trans (conj_unit a)
  have hA : Un A := by
    rw [Un,show A=conj a.val • X from rfl,conjTranspose_smul,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,Complex.star_def,starRingEnd_self_apply,h,one_smul]
    exact hu
  refine ⟨A,?_,by rw [show A=conj a.val • X from rfl,smul_smul,h,one_smul]⟩
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose]
  refine ⟨pair_un hA,?_⟩
  rw [pairGate,det_submatrix_equiv_self,show A=conj a.val • X from rfl,
    det_smul,Fintype.card_fin,← ha,← mul_pow,conj_unit,one_pow]

theorem fourths {A B R S : M4} (ha : Un A) (hb : Un B) (hr : Un R)
    (hd : A.det*B.det*(R.det*S.det) = 1) :
    ∃ a b c d : Circle, a.val^4=A.det ∧ b.val^4=B.det ∧ c.val^4=R.det ∧
      d.val^4=S.det ∧ a.val*b.val*(c.val*d.val) = 1 := by
  obtain ⟨a,h⟩ := fourth ha
  obtain ⟨b,k⟩ := fourth hb
  obtain ⟨c,j⟩ := fourth hr
  let t := times (times a b) c
  let d := flip t
  have he : a.val*b.val*(c.val*d.val) = 1 := by
    rw [← mul_assoc]
    exact (mul_comm t.val _).trans (conj_unit t)
  refine ⟨a,b,c,d,h,k,j,?_,he⟩
  have hm := congrArg (fun z : ℂ => z^4) he
  simp only [mul_pow,h,k,j,one_pow] at hm
  rw [← mul_assoc] at hd hm
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hd) (hm.trans hd.symm)

theorem split (a b c d : Circle) (h : a.val*b.val*(c.val*d.val) = 1) :
    ∃ μ p q : Circle, a.val*conj μ.val = p.val ∧ b.val*conj μ.val = conj p.val ∧
      μ.val*c.val = q.val ∧ μ.val*d.val = conj q.val := by
  obtain ⟨μ,hm⟩ := Rotation.circle_root (times a b)
  change μ.val*μ.val = a.val*b.val at hm
  have p : a.val*conj μ.val * (b.val*conj μ.val) = 1 := by
    calc
      _ = (a.val*b.val)*(conj μ.val*conj μ.val) := by ring
      _ = 1 := by rw [← hm,mul_mul_mul_comm,mul_comm μ.val (conj μ.val),conj_unit,one_mul]
  have q : μ.val*c.val*(μ.val*d.val) = 1 := by rw [mul_mul_mul_comm,hm,h]
  have k (x : Circle) (y : ℂ) (e : x.val*y=1) : y=conj x.val := by
    rw [← one_mul y,← conj_unit x,mul_assoc,e,mul_one]
  exact ⟨μ,times a (flip μ),times μ c,rfl,k _ _ p,rfl,k _ _ q⟩

theorem marker {E : Triple} {X Y : M4} {a b : Circle}
    (hf : F E ((b.val • Y) * (a.val • X)ᴴ) = 0) : F E (Y*Xᴴ) = 0 := by
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    F_unit _ _ _ (by simp [norm_mul,a.property,b.property])] at hf
  exact hf

def zzVec (v : Circle) (i : P) := if i.1=i.2 then v.val else conj v.val
def broadcast (μ v : Circle) : P → ℂ := fun i => conj μ.val * zzVec v i

theorem broadcast_unit (μ v : Circle) : ∀ i, ‖broadcast μ v i‖ = 1 := by
  intro i
  unfold broadcast zzVec
  split <;> simp [norm_mul,μ.property,v.property]

theorem broadcast_eq (μ v : Circle) : diagonal (broadcast μ v) = conj μ.val • zz2 v := by
  ext i j
  by_cases h : i=j <;> simp [broadcast,zzVec,zz2,diagonal_apply,h]

theorem z_ctrl (p : Circle) (A B : D) :
    front (rotZ p) * ctrl A B = ctrl (p.val • A) (conj p.val • B) ∧
    ctrl A B * front (rotZ p) = ctrl (p.val • A) (conj p.val • B) := by
  have e : front (rotZ p) = ctrl (p.val • (1:D)) (conj p.val • (1:D)) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases k <;>
      simp [front,rotZ,ctrl,pzero,pone,diagonal_apply,pick,Complex.star_def]
  simp only [e,ctrl_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,and_self]

