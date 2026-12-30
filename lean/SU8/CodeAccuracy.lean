import SU8.CodeCheck

/-! A reference selector enumerates codewords in a fixed order
to establish an independent error and length bound. -/
open Matrix SU8.Word SU8.PhysicalAudit SU8.Budget
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.Encoding

def precision (ε : ℝ) := ⌈Real.logb 2 (1/ε)⌉₊
theorem precision_bounds {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    1 ≤ precision ε ∧ eta (precision ε) ≤ ε ∧ ε ≤ 2*eta (precision ε) := by
  have h : 1 < 1/ε := (lt_div_iff₀ h0).mpr (by simpa)
  have hp : 0 < Real.logb 2 (1/ε) := Real.logb_pos (by norm_num) h
  have a := Nat.le_ceil (Real.logb 2 (1/ε))
  have b := Nat.ceil_lt_add_one hp.le
  have h2 : (1:ℝ)<2 := by norm_num
  have q := (Real.logb_le_iff_le_rpow h2 (by positivity : 0 < 1/ε)).mp a
  rw [Real.rpow_natCast] at q
  have k := Real.rpow_le_rpow_of_exponent_le h2.le b.le
  rw [Real.rpow_natCast, Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one,
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity : 0 < 1/ε)] at k
  unfold precision eta
  refine ⟨Nat.ceil_pos.mpr hp,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ h0,mul_comm] at q; exact q
  · rw [← mul_div_assoc, mul_one,le_div_iff₀ (by positivity),mul_comm]
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ h0] at k
    exact k

def order (p : ℕ) := Fintype.equivFin (Code p)
def choices (p : ℕ) (R : Mat8) : Finset (Fin (Fintype.card (Code p))) := by
  classical
  exact Finset.univ.filter (fun i : Fin (Fintype.card (Code p)) =>
    Accept p R ((order p).symm i))

open Classical in
def selectWord (p : ℕ) (R : Mat8) : Option (Code p) :=
  if h : (choices p R).Nonempty then some ((order p).symm ((choices p R).min' h)) else none

theorem selection {p : ℕ} {R : Mat8} (hex : ∃ w : Code p, Accept p R w) :
    ∃ w, selectWord p R = some w ∧ Accept p R w ∧
      ∀ v, Accept p R v → order p w ≤ order p v := by
  classical
  obtain ⟨w,hw⟩ := hex
  have mem (v : Code p) (h : Accept p R v) : order p v ∈ choices p R := by
    simp [choices,h]
  have hn : (choices p R).Nonempty := ⟨_,mem w hw⟩
  rw [selectWord,dif_pos hn]
  refine ⟨_,rfl,?_,?_⟩
  · exact (Finset.mem_filter.mp ((choices p R).min'_mem hn)).2
  · intro v hv
    rw [Equiv.apply_symm_apply]
    exact Finset.min'_le _ _ (mem _ hv)

def header (p : ℕ) := 2 * Nat.log 2 (p+1) + 1
def bits (p : ℕ) := payload p + header p

theorem bits_exact (p : ℕ) : bits p = 63*p + 569 + 2 * Nat.log 2 (p+1) := by
  unfold bits payload header; ring

def serialize (p : ℕ) (w : Code p) : Fin (2^payload p) :=
  Fin.castLE (word_length p) (order p w)

theorem serialize_injective (p : ℕ) : Function.Injective (serialize p) := by
  intro w v h
  apply (order p).injective
  have inject {m n : ℕ} (hm : m ≤ n) : Function.Injective (Fin.castLE hm) := by
    intro i j eq; exact Fin.ext (congrArg (fun t : Fin n => t.val) eq)
  exact inject (word_length p) h

theorem sound {p : ℕ} {R U : Mat8} {w : Code p}
    (hin : ‖R-U‖ ≤ 1/2^(p+37)) (h : Accept p R w) :
    ∃ b : ℚ, (b:ℝ) = bound p R (output w) ∧ ‖output w-U‖ ≤ (b:ℝ) ∧ (b:ℝ) < eta p := by
  obtain ⟨b,hb⟩ := q_bound R w
  exact ⟨b,hb,by rw [hb];exact (verifier p R U _ hin).1,by rw [hb]; exact h⟩

/-- A single output from R works simultaneously for all promised targets.
Theorem 2's bit-operation bound is a separate algorithmic question. -/
theorem theorem2_accuracy (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1)
    (R U : Mat8) (hu : Uᴴ * U = 1) (hd : U.det = 1)
    (hin : ‖R-U‖ ≤ 1/2^(precision ε+37)) :
    let p := precision ε
    ∃ (w : Code p) (b : ℚ), selectWord p R = some w ∧
      (∃ x : Domain, matrix8 x = output w) ∧ output w ∈ SU (Fin 8) ∧ QMat (output w) ∧
      (b:ℝ) = bound p R (output w) ∧ ‖output w-U‖ ≤ (b:ℝ) ∧
      (b:ℝ) < eta p ∧ eta p ≤ ε ∧
      (∀ V : Mat8, ‖R-V‖ ≤ 1/2^(p+37) → ‖output w-V‖ ≤ (b:ℝ)) ∧
      bits p = 63*p + 569 + 2*Nat.log 2 (p+1) := by
  obtain ⟨hp,he,_⟩ := precision_bounds h0 h1
  obtain ⟨w,hs,ha,_⟩ := selection (complete hp R U hu hd hin)
  obtain ⟨b,hb,le,lt⟩ := sound hin ha
  refine ⟨w,b,hs,physical_word w,special_word w,q_output w,hb,le,lt,he,?_,bits_exact _⟩
  intro V hv;rw [hb];exact (verifier _ _ _ _ hv).1

end SU8.Encoding
