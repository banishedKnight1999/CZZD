import SU8.RightBlock
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.RightLayers

/-- Controlled in the second tensor factor, in computational order. -/
def sectors (U V : Single) : Pair := U ⊗ₖ pzero + V ⊗ₖ pone
def slc (M : Pair) (i : B) : Single :=
  M.submatrix (fun j => (j,i)) (fun j => (j,i))

theorem slc_zero (U V : Single) : slc (sectors U V) 0 = U := by
  ext i j;simp [slc,sectors,pzero,pone]

theorem slc_one (U V : Single) : slc (sectors U V) 1 = V := by
  ext i j;simp [slc,sectors,pzero,pone]

theorem mult (U V A B' : Single) :
    sectors U V * sectors A B' = sectors (U*A) (V*B') := by
  have h00 : pzero * pzero = pzero := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pzero,Matrix.mul_apply,Fin.sum_univ_two]
  have h01 : pzero * pone = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pzero,pone,Matrix.mul_apply,Fin.sum_univ_two]
  have h10 : pone * pzero = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pzero,pone,Matrix.mul_apply,Fin.sum_univ_two]
  have h11 : pone * pone = pone := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pone,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [sectors,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,
    h00,h01,h10,h11,kronecker_zero,zero_add,add_zero]

theorem sector_adj (U V : Single) : (sectors U V)ᴴ = sectors Uᴴ Vᴴ := by
  have h0 : pzeroᴴ = pzero := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [pzero]
  have h1 : poneᴴ = pone := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [pone]
  simp only [sectors,conjTranspose_add,tensor_adj,h0,h1]

theorem s_same (U : Single) : sectors U U = U ⊗ₖ (1:Single) := by
  have h : pzero + pone = 1 := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [pzero,pone,Matrix.one_apply]
  rw [sectors,← kronecker_add,h]

theorem s_zz (d : Circle) : zz2 d = sectors (rotZ d) (rotZ d)ᴴ := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [zz2,sectors,rotZ,pzero,pone,pick,Complex.star_def,diagonal_apply] <;>
      (intro h;contradiction)

theorem s_z (d : Circle) :
    ((1:Single) ⊗ₖ rotZ d) = sectors (d.val • 1) (conj d.val • 1) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;>
    simp [sectors,rotZ,pzero,pone,pick,Complex.star_def,mul_comm]


def sumIso : P ≃ (B ⊕ B) where
  toFun x := if x.2 = 0 then .inl x.1 else .inr x.1
  invFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  left_inv := by rintro ⟨i,j⟩;fin_cases j <;> rfl
  right_inv := by rintro (i|j) <;> rfl

theorem s_det (U V : Single) : (sectors U V).det = U.det * V.det := by
  apply det_ctrl_general _ U V sumIso
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;>
    simp [sectors,pzero,pone,sumIso]

theorem sector_split {U V : Single} (h : sectors U V ∈ SU P) :
    ∃ (w : Circle) (C D : Single), C ∈ SU B ∧ D ∈ SU B ∧
      U = w.val • C ∧ V = conj w.val • D := by
  have ht : (sectors U V)ᴴ * sectors U V = 1 := uu h
  rw [sector_adj,mult,← one_kronecker_one (m:=B) (n:=B),← s_same] at ht
  have hu : Un U := by simpa only [slc_zero] using congrArg (slc · 0) ht
  have hv : Un V := by simpa only [slc_one] using congrArg (slc · 1) ht
  obtain ⟨w,hw⟩ := Rotation.circle_root ⟨U.det,det_circle hu⟩
  obtain ⟨C,hc,he⟩ := extract hu (z:=w) hw
  have hd := (mem_specialUnitaryGroup_iff.mp h).2
  rw [s_det,← show w.val*w.val = U.det from hw] at hd
  have hg : (flip w).val * (flip w).val = V.det := by
    change conj w.val * conj w.val = V.det
    calc
      _ = conj w.val * conj w.val * (w.val*w.val*V.det) := by rw [hd,mul_one]
      _ = conj w.val*w.val * (conj w.val*w.val) * V.det := by ring
      _ = _ := by rw [conj_unit,one_mul,one_mul]
  obtain ⟨D,hf,hi⟩ := extract hv hg
  exact ⟨w,C,D,hc,hf,he,hi⟩


theorem diag_central {X : Single} {e : B → ℂ} (hd : e 0 ≠ e 1)
    (hc : X * diagonal e = diagonal e * X) {i j : B} (h : i ≠ j) : X i j = 0 := by
  have hn : e i ≠ e j := by
    fin_cases i <;> fin_cases j
    · exact False.elim (h rfl)
    · exact hd
    · exact hd.symm
    · exact False.elim (h rfl)
  by_contra h'
  exact hn (mul_left_cancel₀ h' (by
    have t := congrArg (fun M : Single => M i j) hc
    simp [mul_diagonal,diagonal_mul] at t
    rw [t,mul_comm]))

theorem common_base {K : Pair} {G : Single} (hh : Gᴴ=G) (hn : ¬ Sc G)
    (hc : ∀ i j, blk K i j * G = G * blk K i j) :
    ∃ (L U V : Single), L ∈ SU B ∧
      ((1:Single) ⊗ₖ Lᴴ) * K * ((1:Single) ⊗ₖ L) = sectors U V := by
  obtain ⟨L,hl,e,he⟩ := herm_diag hh
  have hd : e 0 ≠ e 1 := by
    intro h
    apply hn
    rw [← uncov (uu hl) G,he]
    apply cov_sc (uu hl).adj
    refine ⟨e 0,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h,Matrix.one_apply]
  let Y := ((1:Single) ⊗ₖ Lᴴ) * K * ((1:Single) ⊗ₖ L)
  have hy (i j : B) : blk Y i j * diagonal e = diagonal e * blk Y i j := by
    dsimp [Y];rw [blk_right,blk_left,← he]
    change cov L (blk K i j) * cov L G = cov L G * cov L (blk K i j)
    rw [← cov_mul (uu hl),← cov_mul (uu hl),hc]
  have h01 (i j : B) : Y (i,0) (j,1) = 0 :=
    diag_central hd (hy i j) (show (0:B)≠1 by decide)
  have h10 (i j : B) : Y (i,1) (j,0) = 0 :=
    diag_central hd (hy i j) (show (1:B)≠0 by decide)
  refine ⟨L,slc Y 0,slc Y 1,hl,?_⟩
  change Y = _
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases b <;> fin_cases d <;> simp [slc,sectors,pzero,pone,h01,h10]


theorem diag_bar {X : Single} (hx : X ∈ SU B) : X 1 1 = conj (X 0 0) :=
  congrArg (fun W : Single => W 1 1) (spin_form hx)

theorem kill_trace (X : Single) (h : X 1 1 = conj (X 0 0)) :
    ∃ z : Circle, (rotZ z * X * rotZ z).trace = 0 := by
  obtain ⟨x,y,hu,he⟩ := Junction.circle_choice (X 0 0).re (-(X 0 0).im)
  obtain ⟨w,hx,hy⟩ := LeftBorder.circle_of_sq _ _ hu
  obtain ⟨z,hz⟩ := Rotation.circle_root w
  refine ⟨z,?_⟩
  rw [tr2]
  simp [rotZ,pick,diagonal_mul,mul_diagonal,h,Complex.star_def]
  calc
    _ = w.val * X 0 0 + conj (w.val * X 0 0) := by rw [← hz];simp;ring
    _ = 0 := by apply Complex.ext <;> simp [hx,hy] <;> linarith

theorem match_trace {X Y : Single} (hx : X ∈ SU B) (hy : Y ∈ SU B) :
    ∃ z : Circle, (rotZ z * X * rotZ z).trace = (rotZ z * Y * rotZ z).trace := by
  obtain ⟨z,hz⟩ := kill_trace (X-Y) (by rw [Matrix.sub_apply,Matrix.sub_apply,
    diag_bar hx,diag_bar hy,map_sub])
  rw [Matrix.mul_sub,Matrix.sub_mul,trace_sub,sub_eq_zero] at hz
  exact ⟨z,hz⟩

theorem plus_z {l : Layer} (hl : l.x = oneC) (z : Circle) :
    ({l with x := z} : Layer).pos = (rotZ z ⊗ₖ (1:Single)) * l.pos := by
  simp only [Layer.pos,hl,rotZ_one,← Matrix.mul_assoc,← mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul]

theorem minus_z {l : Layer} (hl : l.x = oneC) (z : Circle) :
    ({l with x := z} : Layer).neg = ((rotZ z)ᴴ ⊗ₖ (1:Single)) * l.neg := by
  simp only [Layer.neg,hl,← z_adjoint,rotZ_one,conjTranspose_one,← Matrix.mul_assoc,
    ← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]


theorem commute (A B' : Single) :
    ((1:Single) ⊗ₖ B') * (A ⊗ₖ (1:Single)) = (A ⊗ₖ (1:Single)) * ((1:Single) ⊗ₖ B') := by
  simp [← mul_kronecker_mul]

def prep (l : Layer) (L : Single) (H : Pair) :=
  ((1:Single) ⊗ₖ Lᴴ) * (l.pos * H * l.negᴴ) * ((1:Single) ⊗ₖ L)

theorem prep_change {l : Layer} (hl : l.x = oneC) (L : Single) (H : Pair) (z : Circle) :
    prep {l with x := z} L H =
    (rotZ z ⊗ₖ (1:Single)) * prep l L H * (rotZ z ⊗ₖ (1:Single)) := by
  rw [prep,prep,plus_z hl,minus_z hl,conjTranspose_mul,tensor_adj,
    conjTranspose_conjTranspose,conjTranspose_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1:Single) ⊗ₖ Lᴴ),commute,Matrix.mul_assoc,commute (rotZ z) L]

/-- A single right layer reaches a pair of isospectral SU(2) sectors
after separating off reciprocal scalar phases (9.2)–(9.3). -/
theorem balanced {H : Pair} (hu : H ∈ SU P) (hg : RightAlignment.good H) :
    ∃ (l : Layer) (L : Single) (w : Circle) (U V : Single),
      L ∈ SU B ∧ U ∈ SU B ∧ V ∈ SU B ∧ U.trace = V.trace ∧
      prep l L H = sectors (w.val • U) (conj w.val • V) := by
  obtain ⟨l,G,hx,hh,hn,hc⟩ := aligned_layer hu hg
  obtain ⟨L,C,D,hl,he⟩ := common_base hh hn hc
  have hs : sectors C D ∈ SU P := by
    rw [← he]
    exact (SU P).mul_mem ((SU P).mul_mem (tensor_su (SU B).one_mem (adj hl))
      ((SU P).mul_mem ((SU P).mul_mem (lp l) hu) (adj (ln l))))
      (tensor_su (SU B).one_mem hl)
  obtain ⟨w,U,V,hU,hV,rfl,rfl⟩ := sector_split hs
  obtain ⟨z,hz⟩ := match_trace hU hV
  refine ⟨{l with x := z},L,w,_,_,hl,(SU B).mul_mem ((SU B).mul_mem (zu z) hU) (zu z),
    (SU B).mul_mem ((SU B).mul_mem (zu z) hV) (zu z),hz,?_⟩
  rw [prep_change hx,prep,he,← s_same,mult,mult,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul]

end SU8.RightLayers
