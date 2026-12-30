import SU8.CodeTable
import SU8.CodeVerifier

/-! The full finite alphabet and its matrix decoder at precision p.
The single Boolean field can be applied as -I on the first input wire.
No access to the unknown exact U is used in the acceptance test. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Budget SU8.Fiber
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.Encoding

variable {p : ℕ}

def signedTable (w : Code p) : Gate :=
  if w.1 then -decode (table w.2) else decode (table w.2)
def output (w : Code p) : Mat8 :=
  (signedTable w).submatrix index.symm index.symm

theorem special_word (w : Code p) : output w ∈ SU (Fin 8) := by
  apply relabel
  have h : decode (table w.2) ∈ SU T := word_su _
  unfold signedTable
  split
  · have e := (SU T).mul_mem minus_su h
    rw [neg_mul,Matrix.one_mul] at e; exact e
  · exact h

theorem physical_word (w : Code p) : ∃ x : Domain, matrix8 x = output w := by
  apply (matrix8_exact _).mpr
  have h := special_word w
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose] at h
  exact h

theorem norm_index (A B : Gate) :
    F (A.submatrix index.symm index.symm - B.submatrix index.symm index.symm) = F (A-B) := by
  apply congrArg Real.sqrt
  apply Fintype.sum_equiv index.symm
  intro i
  apply Fintype.sum_equiv index.symm
  intro j
  rfl

theorem covering (p : ℕ) (U : Mat8) (hu : Uᴴ*U = 1) (hd : U.det = 1) :
    ∃ w : Code p, F (output w - U) ≤ 189 / denom p := by
  obtain ⟨x,hx⟩ := (matrix8_exact U).mpr ⟨hu,hd⟩
  let z := pack (fields x)
  obtain ⟨a,h⟩ := round_table p z
  obtain ⟨_,_,s,hs,e⟩ := table_error h
  have hbit : ∃ q : Bool, signedTable (p:=p) (q,a) = s • decode (table a) := by
    rcases hs with rfl|rfl
    · exact ⟨false,by simp [signedTable]⟩
    · exact ⟨true,by simp [signedTable]⟩
  obtain ⟨q,hq⟩ := hbit
  have hu' : U = (decode z).submatrix index.symm index.symm := by
    rw [← hx,show decode z = physical (fields x) from decode_pack _]; rfl
  refine ⟨(q,a),?_⟩
  rw [output,hu',norm_index,hq]
  have hr : root T ≤ 3 := by
    rw [root,dim];norm_num;exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hn := denom_pos p
  apply e.trans
  exact (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (63:ℕ)/denom p)).trans_eq (by norm_num;ring)

theorem small_enough (hp : 1 ≤ p) :
    189 / denom p + 1170/grid p + 1/scale p < eta p := by
  have h : 189/denom p ≤ 3/4 * eta p := by
    rw [div_le_iff₀ (denom_pos p)]
    linarith only [denom_eta p hp,eta_pos p]
  rw [show 1170 / grid p = 1170 * (1/grid p) by ring,inv_grid,inv_scale]
  linarith only [h,eta_pos p]

def Accept (p : ℕ) (R : Mat8) (w : Code p) : Prop := bound p R (output w) < eta p

theorem complete (hp : 1 ≤ p) (R U : Mat8) (hu : Uᴴ*U = 1) (hd : U.det = 1)
    (hin : ‖R-U‖ ≤ 1/2^(p+37)) : ∃ w : Code p, Accept p R w := by
  obtain ⟨w,h⟩ := covering p U hu hd
  refine ⟨w,?_⟩
  apply (verifier p R U (output w) hin).2.trans
  exact lt_of_le_of_lt (add_le_add_right (add_le_add_right h _) _) (small_enough hp)

theorem digit_card (p : ℕ) : Fintype.card (Digit p) = 2^(p+9)-1 := by
  unfold Digit
  rw [Fintype.card_Icc,Int.card_Icc,radius]
  have e : (2:ℤ)^(p+8) = (↑((2:ℕ)^(p+8)) : ℤ) := by push_cast;rfl
  rw [e, show p+9=p+8+1 by omega,pow_succ 2 (p+8)]
  generalize (2:ℕ)^(p+8) = a
  omega

theorem word_card (p : ℕ) : Fintype.card (Code p) = 2 * (2^(p+9)-1)^63 := by
  simp only [Code,Packets,Block,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fun,Fintype.card_fin,digit_card,← pow_mul,← pow_add]

def payload (p : ℕ) : ℕ := 1 + 63*(p+9)

theorem word_length (p : ℕ) : Fintype.card (Code p) ≤ 2^payload p := by
  rw [word_card,payload,pow_add _ 1,pow_one,mul_comm 63, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

end SU8.Encoding
