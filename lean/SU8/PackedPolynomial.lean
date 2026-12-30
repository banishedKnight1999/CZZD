import SU8.PackedLane
import SU8.Residue

/-! Kronecker substitution in F₁₀₀₉[z] up to z^655. The bounds
below keep each coefficient of a product below 2³². -/
open Polynomial Finset SU8.Residue
noncomputable section
namespace SU8.PackedLane
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

def size : ℕ := 655
def encode (n : ℕ) (p : K[X]) : ℕ :=
  ∑ i ∈ range n, (p.coeff i).val * base^i

def unpack (n : ℕ) (p : K[X]) : ℕ[X] :=
  ∑ i ∈ range n, C (p.coeff i).val * X^i

abbrev toK := Nat.castRingHom K

theorem encode_step (n : ℕ) (p : K[X]) :
    encode (n+1) p = (p.coeff 0).val+base*encode n p.divX := by
  rw [encode,Finset.sum_range_succ',encode,Finset.mul_sum,add_comm]
  simp only [coeff_divX,pow_zero,mul_one,pow_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem encode_unpacked (n : ℕ) (p : K[X]) : (unpack n p).eval base = encode n p := by
  change (evalRingHom base) (unpack n p) = _
  rw [unpack,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change eval base (C _ * X^i) = _
  rw [eval_mul,eval_C,eval_pow,eval_X]

theorem unpacked (n : ℕ) (p : K[X]) (i : ℕ) (hi : i < n) :
    (unpack n p).coeff i = (p.coeff i).val := by
  simp [unpack,finset_sum_coeff,coeff_C_mul_X_pow,hi]

theorem reduce_raw (n : ℕ) (p : ℕ[X]) (h : ∀ i < n, p.coeff i < 2^32) :
    p.eval base % base^n = encode n (p.map toK) + 1009*quot n (p.eval base) := by
  induction n generalizing p with
  | zero =>
    simp [encode,quot,mask,repeatOne,Nat.mod_one]
  | succ n ih =>
    have hd : (p.map toK).divX = p.divX.map toK := by
      ext i
      simp [coeff_divX]
    rw [Residue.unpack_step,encode_step,hd,coeff_map,Nat.coe_castRingHom,ZMod.val_natCast]
    exact lane_step _ _ _ _ (h 0 (Nat.succ_pos _)) (ih p.divX fun i hi => by
      rw [coeff_divX];exact h (i+1) (Nat.succ_lt_succ hi))

theorem reduce_eval (n : ℕ) (p : ℕ[X]) (h : ∀ i < n, p.coeff i < 2^32) :
    reduce n (p.eval base) = encode n (p.map toK) := by
  rw [reduce,reduce_raw _ _ h,Nat.add_sub_cancel]

theorem encode_congr {n : ℕ} {p q : K[X]} (h : ∀ i < n, p.coeff i = q.coeff i) :
    encode n p = encode n q :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem agree {n : ℕ} {p q : K[X]} (h : encode n p = encode n q) :
    ∀ i < n, p.coeff i = q.coeff i := by
  induction n generalizing p q with
  | zero => simp
  | succ n ih =>
    have l (t : K) : t.val < base := (ZMod.val_lt t).trans (by decide)
    rw [encode_step,encode_step] at h
    have h₀ := congrArg (fun a => a % base) h
    have h₁ := congrArg (fun a => a / base) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (l _)] at h₀
    simp only [Nat.add_mul_div_left _ _ (by decide : 0 < base),
      Nat.div_eq_of_lt (l _),zero_add] at h₁
    intro i hi
    cases i with
    | zero => exact ZMod.val_injective _ h₀
    | succ j => simpa only [coeff_divX] using ih h₁ j (Nat.lt_of_succ_lt_succ hi)

theorem unpack_reduced {i n : ℕ} (p : K[X]) (hi : i < n) :
    ((unpack n p).map toK).coeff i = p.coeff i := by
  rw [coeff_map,unpacked _ _ _ hi,Nat.coe_castRingHom,ZMod.natCast_zmod_val]

theorem small {i n : ℕ} (p : K[X]) (hi : i < n) : (unpack n p).coeff i ≤ 1008 := by
  rw [unpacked _ _ _ hi]
  exact Nat.le_of_lt_succ (ZMod.val_lt _)

theorem encode_add (p q : K[X]) :
    reduce size (encode size p + encode size q) = encode size (p+q) := by
  rw [← encode_unpacked,← encode_unpacked,← eval_add,reduce_eval,Polynomial.map_add]
  · apply encode_congr
    intro i hi
    rw [coeff_add,coeff_add,unpack_reduced _ hi,unpack_reduced _ hi]
  · intro i hi
    rw [coeff_add]
    exact (Nat.add_le_add (small _ hi) (small _ hi)).trans_lt (by decide)

theorem encode_mul (p q : K[X]) :
    reduce size (encode size p * encode size q) = encode size (p*q) := by
  rw [← encode_unpacked,← encode_unpacked,← eval_mul,reduce_eval,Polynomial.map_mul]
  · apply encode_congr
    intro i hi
    rw [coeff_mul,coeff_mul]
    apply sum_congr rfl
    rintro ⟨j,k⟩ hj
    have he : j+k=i := mem_antidiagonal.mp hj
    rw [unpack_reduced _ (show j<size by omega),unpack_reduced _ (show k<size by omega)]
  · intro i hi
    rw [coeff_mul]
    have step (a : ℕ × ℕ) (ha : a ∈ antidiagonal i) :
        (unpack size p).coeff a.1 * (unpack size q).coeff a.2 ≤ 1008*1008 := by
      have := mem_antidiagonal.mp ha
      exact Nat.mul_le_mul (small _ (by omega)) (small _ (by omega))
    apply (Finset.sum_le_sum step).trans_lt
    rw [sum_const,smul_eq_mul,Nat.card_antidiagonal]
    exact (Nat.mul_le_mul_right _ hi).trans_lt (by decide)

theorem encode_C (x : K) : encode size (C x) = x.val := by
  rw [encode,sum_eq_single 0]
  · simp
  · intro i _ hi; simp [coeff_C,hi,Ne.symm hi]
  · simp [size]

theorem encode_X : encode size X = base := by
  rw [encode,sum_eq_single 1]
  · simp [show (1:K).val = 1 by decide]
  · intro i _ hi; simp [hi,Ne.symm hi,coeff_X]
  · simp [size]

end SU8.PackedLane
