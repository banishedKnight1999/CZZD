import SU8.TransformRoots

/-! A radix-two transform. Each stage reuses the two subtransforms
for both halves of its output. -/
open Finset
noncomputable section
namespace SU8.BinaryTransform
set_option maxHeartbeats 900000

variable {R : Type} [CommRing R] {s : ℕ} {w : R}

theorem split_sum (n : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (2*n), f i =
      ∑ i ∈ range n, f (2*i) + ∑ i ∈ range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ]
    ring

def transform (s : ℕ) (w : R) (f : ℕ → R) (j : ℕ) :=
  ∑ i ∈ range (2^s), f i * w^(j*i)

theorem periodic (h : Turn s w) (f : ℕ → R) (j : ℕ) :
    transform s w f (j+2^s) = transform s w f j := by
  unfold transform
  apply sum_congr rfl
  intro i _
  rw [add_mul,pow_add,pow_mul w (2^s:ℕ),h.period,one_pow,mul_one]

def evens (f : ℕ → R) := fun i => f (2*i)
def odds (f : ℕ → R) := fun i => f (2*i+1)

theorem left (s : ℕ) (w : R) (f : ℕ → R) (j : ℕ) :
    transform (s+1) w f j =
      transform s (w^2) (evens f) j + w^j * transform s (w^2) (odds f) j := by
  rw [transform,pow_succ',split_sum,transform,transform,mul_sum]
  congr 1
  · apply sum_congr rfl;intro i _
    rw [evens,← pow_mul,mul_left_comm j]
  · apply sum_congr rfl;intro i _
    rw [odds,← pow_mul,mul_add,mul_one,mul_left_comm j,pow_add]
    ring

theorem right (h : Turn (s+1) w) (f : ℕ → R) (j : ℕ) :
    transform (s+1) w f (j+2^s) =
      transform s (w^2) (evens f) j - w^j * transform s (w^2) (odds f) j := by
  rw [left,periodic h.half,periodic h.half,pow_add]
  change w^(2^s:ℕ) = -1 at h
  rw [h];ring

def butterfly (s : ℕ) (w : R) (a b : ℕ → R) (j : ℕ) :=
  if j < 2^s then a j + w^j * b j
  else let i := j-2^s; a i - w^i * b i

def fft : ℕ → R → (ℕ → R) → ℕ → R
  | 0, _, f => f
  | k+1, u, f => butterfly k u (fft k (u^2) (evens f)) (fft k (u^2) (odds f))

theorem computes (h : Turn s w) (f : ℕ → R) {j : ℕ} (hj : j < 2^s) :
    fft s w f j = transform s w f j := by
  induction s generalizing f w j with
  | zero => have he : j = 0 := by simpa using hj
            simp [he,fft,transform]
  | succ s ih =>
    rw [fft,butterfly]
    split
    next e => rw [ih h.half _ e,ih h.half _ e,left]
    next e =>
      have he : j-2^s < 2^s := by rw [pow_succ] at hj;omega
      have k := right h f (j-2^s)
      rw [Nat.sub_add_cancel (le_of_not_gt e)] at k
      dsimp only
      rw [ih h.half _ he,ih h.half _ he,k]

end SU8.BinaryTransform
