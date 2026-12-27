import SU8.Cartan
import SU8.CenterBridge

/-! # Left boundary by parity blocks
In a positively oriented Bell eigenbasis, the vanishing real trace pairs
the eigenphases by negative conjugation. The two ordinary parity blocks
then give homogeneous equations on circles. No singular spectra are excluded. -/
open Matrix SU8.Fiber SU8.Selection SU8.Word SU8.Cartan
open SU8.Reconstruct SU8.CenterBridge
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.LeftBorder

abbrev J := pauliY ⊗ₖ pauliY

theorem cert {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} :
    A ∈ SU ι ↔ Un A ∧ A.det = 1 := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose]; rfl

theorem zzSU (z : Circle) : zz2 z ∈ SU P := by
  refine cert.mpr ⟨zz2_unit z,?_⟩
  rw [zz2,det_diagonal,Fintype.prod_prod_type,Fin.prod_univ_two,Fin.prod_univ_two,Fin.prod_univ_two]
  change (z.val * conj z.val) * (conj z.val * z.val) = 1
  rw [mul_comm z.val,norm_cancel z.property,one_mul]

theorem jSU : J ∈ SU P := by
  have hs : J = spin 0 1 ⊗ₖ spin 0 (-1) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [J,spin,pauliY,kroneckerMap_apply,Complex.I_mul_I]
  rw [hs]
  exact tensor_su (spin_su (by simp)) (spin_su (by simp))

theorem magic_spin : magicᴴ * J = magicᵀ := by
  rw [magic,conjTranspose_smul,Matrix.smul_mul,transpose_smul,Complex.star_def,Complex.conj_ofReal]
  congr 1
  ext i ⟨j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Matrix.mul_apply,base,J,pauliY,kroneckerMap_apply,Fintype.sum_prod_type,
      Fin.sum_univ_two,Complex.star_def,Complex.I_mul_I]

theorem j_sym : Jᵀ = J := by
  have hy : pauliYᵀ = -pauliY := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]
  ext ⟨i,j⟩ ⟨k,l⟩
  change pauliYᵀ i k * pauliYᵀ j l = pauliY i k * pauliY j l
  rw [hy,Matrix.neg_apply,Matrix.neg_apply,neg_mul_neg]

theorem bell_sym {K : Pair} (hs : K = J * Kᵀ * J) : (toBell K)ᵀ = toBell K := by
  have h := congrArg Matrix.transpose magic_spin
  rw [transpose_mul,j_sym,transpose_transpose] at h
  conv_rhs => rw [toBell,hs]
  rw [toBell,transpose_mul,transpose_mul,← magic_spin]
  conv_rhs => arg 2; rw [← h]
  have hJJ : J * J = 1 := by
    have hj : Jᴴ = J := by
      have hy : pauliYᴴ = pauliY := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY,Complex.star_def]
      rw [J,tensor_adj,hy]
    simpa only [Un,hj] using (cert.mp jSU).1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J J,hJJ,Matrix.one_mul]

theorem zz_comm (z : Circle) : J * zz2 z = zz2 z * J := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [zz2,mul_diagonal,diagonal_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [J,pauliY,kroneckerMap_apply]

theorem circle_of_sq (x y : ℝ) (h : x^2+y^2 = 1) :
    ∃ z : Circle, z.val.re=x ∧ z.val.im=y := by
  refine ⟨⟨⟨x,y⟩,?_⟩,rfl,rfl⟩
  rw [Complex.norm_def,Complex.normSq_apply,← pow_two,← pow_two]
  change Real.sqrt (x^2+y^2) = 1
  rw [h,Real.sqrt_one]

theorem zz_spin (z : Circle) : zz2 z = interaction pauliZ z := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    apply Complex.ext <;>
    simp [zz2,interaction,pauliZ,kroneckerMap_apply,Matrix.one_apply,diagonal_apply] <;> first | ring1 | rw [if_neg (by decide),if_neg (by decide)]

theorem zz_square {v z : Circle} (h : v.val*v.val=z.val) : zz2 v * zz2 v = zz2 z := by
  rw [zz2,zz2,diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i
  rw [← h,map_mul]; split <;> rfl

theorem makeV {K : Pair} (hu : K ∈ SU P) (hs : K = J * Kᵀ * J) :
    ∃ v : Circle, let L := zz2 v * K * zz2 v
                  L ∈ SU P ∧ L = J * Lᵀ * J ∧ L.trace.re = 0 := by
  obtain ⟨x,y,hh,h⟩ := Junction.circle_choice K.trace.re (-((pauliZ ⊗ₖ pauliZ) * K).trace.im)
  obtain ⟨z,hx,hy⟩ := circle_of_sq x y hh
  obtain ⟨v,hv⟩ := Rotation.circle_root z
  refine ⟨v,((SU P).mul_mem ((SU P).mul_mem (zzSU v) hu) (zzSU v)),?_,?_⟩
  · have ht : (zz2 v)ᵀ = zz2 v := diagonal_transpose _
    conv_lhs => rw [hs]
    rw [transpose_mul,transpose_mul,ht,← Matrix.mul_assoc J (zz2 v),zz_comm,Matrix.mul_assoc _ (Kᵀ * zz2 v),Matrix.mul_assoc Kᵀ,← zz_comm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc J (zz2 v),zz_comm,Matrix.mul_assoc]
  · rw [trace_mul_cycle,zz_square hv,zz_spin,interaction,add_mul,Matrix.smul_mul,
      Matrix.smul_mul,Matrix.one_mul,trace_add,trace_smul,trace_smul]
    simp [Complex.mul_re,Complex.mul_im,hx,hy]
    linarith

abbrev C4 := SU8.Marker.M4

/-- Proper cyclic permutation of the three non-scalar Bell coordinates. -/
def shift : C4 := !![1,0,0,0; 0,0,0,1; 0,1,0,0; 0,0,1,0]

theorem shift_rotation : Rotation4 shift := by
  have hr : shiftᴴ = shiftᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [shift]
  have hu : shiftᴴ * shift = 1 := by
    rw [hr]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [shift,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]
  have h2 : shift * shift = shiftᴴ := by
    rw [hr]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [shift,Matrix.mul_apply,Fin.sum_univ_four]
  refine ⟨hu,hr,?_⟩
  have eq := congrArg Matrix.det hu
  rw [det_mul,hr,det_transpose,det_one] at eq
  have eq' := congrArg Matrix.det h2
  rw [det_mul,hr,det_transpose,eq] at eq'
  exact eq'.symm

theorem shift_signs (x y z : S1) :
    diagonal (signs x y z) * shift = shift * diagonal (signs y z x) := by
  ext i j
  rw [diagonal_mul,mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [shift,signs] <;> ring

theorem shift_eigen {W O : C4} {x y z : S1} (ho : Rotation4 O)
    (he : W * O = O * diagonal (signs x y z)) :
    Rotation4 (O * shift) ∧ W * (O * shift) = (O * shift) * diagonal (signs y z x) := by
  refine ⟨⟨ho.un.mul shift_rotation.un,?_,?_⟩,?_⟩
  · rw [conjTranspose_mul,transpose_mul,ho.real,shift_rotation.real]
  · rw [det_mul,ho.det,shift_rotation.det,one_mul]
  · rw [← Matrix.mul_assoc,he,Matrix.mul_assoc,shift_signs,Matrix.mul_assoc]

theorem normalize_spectrum {W : C4} (hu : Un W) (hd : W.det = 1)
    (hs : Wᵀ = W) (ht : W.trace.re = 0) :
    ∃ (O : C4) (x y z : S1), Rotation4 O ∧
      W * O = O * diagonal (signs x y z) ∧ z.val.re = 0 := by
  obtain ⟨O,d,ho,he⟩ := oriented hs hu
  have hf : diagonal d = Oᴴ * W * O := by
    rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,show Oᴴ * O = 1 from ho.un,Matrix.one_mul]
  have hf' : Un (diagonal d) := hf.symm ▸ ((ho.un.adj.mul hu).mul ho.un)
  have hdet : (diagonal d).det = 1 := by
    rw [hf,ho.real,det_mul,det_mul,det_transpose,ho.det,hd,one_mul,one_mul]
  obtain ⟨x,y,z,rfl⟩ := signed_circles d hf' hdet
  have h : (diagonal (signs x y z)).trace.re = 0 := by
    rw [hf,trace_mul_cycle,ho.un.right,Matrix.one_mul,ht]
  have h0 : 4 * x.val.re * y.val.re * z.val.re = 0 := by
    rw [trace_diagonal,Fin.sum_univ_four] at h
    simp [signs,Complex.mul_re,Complex.mul_im] at h
    linarith
  rw [mul_eq_zero,mul_eq_zero,mul_eq_zero] at h0
  rcases h0 with ((hh|hh)|hh)|hh
  · norm_num at hh
  · obtain ⟨hr,hh'⟩ := shift_eigen ho he
    exact ⟨_,y,z,x,hr,hh',hh⟩
  · obtain ⟨hr,hh'⟩ := shift_eigen ho he
    obtain ⟨hr',hh''⟩ := shift_eigen hr hh'
    exact ⟨_,z,x,y,hr',hh'',hh⟩
  · exact ⟨O,x,y,z,ho,he,hh⟩

/-- Parity blocks in the order (00,11) and (01,10). -/
def parity (A B' : Single) : Pair := Matrix.of fun i j =>
  if i.1=i.2 then (if j.1=j.2 then A i.1 j.1 else 0)
  else (if j.1=j.2 then 0 else B' i.1 j.1)

theorem parity_mul (A B' C D' : Single) :
    parity A B' * parity C D' = parity (A*C) (B'*D') := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [parity,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

def plain (x : ℂ) : Single :=
  !![(x.im:ℂ)*Complex.I, -(x.re:ℂ); -(x.re:ℂ), (x.im:ℂ)*Complex.I]

theorem mirror_spectrum (x y z : S1) (hz : z.val.re=0) :
    signs x y z 2 = -conj (signs x y z 1) ∧ signs x y z 3 = -conj (signs x y z 0) := by
  constructor <;> apply Complex.ext <;> simp [signs,Complex.mul_re,Complex.mul_im,hz]

set_option maxHeartbeats 800000 in
theorem paired_spectrum {d : Fin 4 → ℂ}
    (h₂ : d 2 = -conj (d 1)) (h₃ : d 3 = -conj (d 0)) :
    toPair (diagonal d) = parity (plain (d 1)) (plain (d 0)) := by
  have hw : (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) = 1/2 := by
    have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [← Complex.ofReal_mul,show Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1/2 by nlinarith]
    norm_num
  rw [toPair,magic,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hw]
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  simp only [mul_diagonal,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    apply Complex.ext <;>
    simp [parity,plain,base,Matrix.mul_apply,Fin.sum_univ_four,diagonal_apply,h₂,h₃,
      Complex.star_def,Complex.mul_re,Complex.mul_im] <;> ring

theorem local_parity {K : Pair} (hu : K ∈ SU P) (hs : K = J * Kᵀ * J)
    (ht : K.trace.re = 0) :
    ∃ (A B' : Single) (x y : ℂ), A ∈ SU B ∧ B' ∈ SU B ∧
      K = (A ⊗ₖ B') * parity (plain x) (plain y) * (A ⊗ₖ B')ᴴ := by
  have htr : (toBell K).trace.re = 0 := by
    rw [toBell,trace_mul_cycle,magic_cogram,Matrix.one_mul,ht]
  obtain ⟨O,x,y,z,ho,he,hz⟩ := normalize_spectrum (bell_unit (cert.mp hu).1)
    ((bell_det K).trans (cert.mp hu).2) (bell_sym hs) htr
  obtain ⟨A,B',ha,hb,hp⟩ := lift_rotation ho
  obtain ⟨h₂,h₃⟩ := mirror_spectrum x y z hz
  have hh : toPair Oᴴ = (toPair O)ᴴ := by
    rw [toPair,toPair,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  refine ⟨A,B',signs x y z 1,signs x y z 0,ha,hb,?_⟩
  rw [← hp,← hh,← paired_spectrum h₂ h₃,← pair_mul,← pair_mul,← he,
    Matrix.mul_assoc,ho.un.right,Matrix.mul_one,pair_bell]

end SU8.LeftBorder
