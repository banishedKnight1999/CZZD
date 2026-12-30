import SU8.Butterflies

/-! Zero padding makes the cyclic convolution equal to the ordinary
coefficient product, including the unused final coefficient. -/
open Finset
noncomputable section
namespace SU8.BinaryTransform
set_option maxHeartbeats 900000

variable {R : Type} [CommRing R] {s : ℕ} {w : R}

def coeff {A : Type} [Semiring A] (m : ℕ) (f g : ℕ → A) (j : ℕ) :=
  ∑ i ∈ range m, ∑ k ∈ range m, if i+k = j then f i*g k else 0

def pad (m : ℕ) (f : ℕ → R) (i : ℕ) := if i < m then f i else 0

theorem half_sum (s : ℕ) (w : R) (f : ℕ → R) (j : ℕ) :
    transform (s+1) w (pad (2^s) f) j = ∑ i ∈ range (2^s), f i*w^(j*i) := by
  rw [transform,pow_succ,mul_two,sum_range_add]
  have e : ∑ i ∈ range (2^s), pad (2^s) f (2^s + i)*w^(j*(2^s + i)) = 0 :=
    sum_eq_zero (fun i _ => by simp [pad])
  rw [e,add_zero]
  exact sum_congr rfl (fun i hi => by rw [pad,if_pos (mem_range.mp hi)])

theorem wraps {t j m : ℕ} (ht : t < m) (hj : j < m) : m ∣ t+(m-j) ↔ t = j := by
  have hp : 0 < t+(m-j) := by omega
  constructor
  · intro h
    have u := Nat.le_of_dvd hp h
    rcases u.eq_or_lt with eq|lt
    · omega
    have d := Nat.dvd_sub h (dvd_refl m)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) d
    omega
  · rintro rfl
    rw [Nat.add_sub_of_le ht.le]

theorem combine (h : Turn (s+1) w) (f g : ℕ → R) {j : ℕ} (hj : j < 2^(s+1)) :
    transform (s+1) w (fun t =>
        transform (s+1) w (pad (2^s) f) t * transform (s+1) w (pad (2^s) g) t)
      (2^(s+1)-j) = ((2^(s+1):ℕ):R)*coeff (2^s) f g j := by
  rw [transform]
  simp only [half_sum,sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm,coeff,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hn : i+k < 2^(s+1) := by
    rw [pow_succ];have := mem_range.mp hi;have := mem_range.mp hk;omega
  have e (t : ℕ) : f i * w^(t*i) * (g k * w^(t*k)) * w^((2^(s+1)-j)*t) =
      f i*g k * w^(t*(i+k+(2^(s+1)-j))) := by
    rw [mul_add t,mul_add t,pow_add w,pow_add w,mul_comm (2^(s+1)-j) t]
    ring
  simp only [e,← mul_sum]
  rw [← waves,orthogonal h]
  by_cases h₁ : i+k = j
  · rw [if_pos ((wraps hn hj).mpr h₁),if_pos h₁,mul_comm]
  · rw [if_neg (mt (wraps hn hj).mp h₁),if_neg h₁,mul_zero,mul_zero]

def reverse (m j : ℕ) := if j = 0 then 0 else m-j

theorem reverse_lt {m j : ℕ} (h : j < m) : reverse m j < m := by
  rw [reverse];split <;> omega

def convolve (s : ℕ) (w : R) (f g : ℕ → R) (j : ℕ) :=
  fft (s+1) w (fun t => fft (s+1) w (pad (2^s) f) t * fft (s+1) w (pad (2^s) g) t)
    (reverse (2^(s+1)) j)

theorem coefficient (h : Turn (s+1) w) (f g : ℕ → R) {j : ℕ} (hj : j < 2^(s+1)) :
    convolve s w f g j = ((2^(s+1):ℕ):R)*coeff (2^s) f g j := by
  rw [convolve,computes h _ (reverse_lt hj),← combine h _ _ hj]
  let a := fun t => transform (s+1) w (pad (2^s) f) t * transform (s+1) w (pad (2^s) g) t
  have e : transform (s+1) w a (reverse (2^(s+1)) j) = transform (s+1) w a (2^(s+1)-j) := by
    rw [reverse];split
    next he => rw [he,Nat.sub_zero];simpa using (periodic h a 0).symm
    rfl
  rw [← e]
  unfold transform
  exact sum_congr rfl fun i hi => by
    dsimp only [a]
    rw [computes h _ (mem_range.mp hi),computes h _ (mem_range.mp hi)]

end SU8.BinaryTransform
