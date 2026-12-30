import SU8.WireFormat
import SU8.PackingBound

/-! Apply the 63-dimensional packing argument to arbitrary
binary-string decoders, including those that output nonunitary matrices. -/
open SU8.Encoding
noncomputable section
namespace SU8.WireFormat
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {p : ℕ}
open Matrix
open scoped Matrix.L2OpNorm

abbrev Short (L : ℕ) := Σ j : Fin (L+1), Fin j.val → Bool
def list {L : ℕ} (s : Short L) := List.ofFn s.2

theorem card_short (L : ℕ) : Fintype.card (Short L) + 1 = 2^(L+1) := by
  have h (n : ℕ) : (∑ j ∈ Finset.range n, 2^j) + 1 = (2:ℕ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,pow_succ];omega
  simp only [Short,Fintype.card_sigma,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range]
  exact h _

theorem represent {L : ℕ} (s : List Bool) (t : s.length ≤ L) :
    ∃ v : Short L, list v = s :=
  ⟨⟨⟨s.length,Nat.lt_succ_of_le t⟩,s.get⟩,List.ofFn_get _⟩

theorem optimal {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1)
    (D : List Bool → Packing.Mat) (L : ℕ)
    (h : ∀ U : Packing.Mat, Uᴴ*U=1 → U.det=1 →
      ∃ b : List Bool, b.length ≤ L ∧ ‖D b - U‖ ≤ ε) :
    63*precision ε ≤ L+1890 := by
  refine Packing.information_lower (fun s : Short L => D (list s)) L ?_ h₀ h₁ ?_
  · have := card_short L
    omega
  · intro U hu hd
    obtain ⟨b,t,u⟩ := h U hu hd
    obtain ⟨v,rfl⟩ := represent b t
    exact ⟨v,u⟩

theorem comparison {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1)
    (D : List Bool → Packing.Mat) (L : ℕ)
    (h : ∀ U : Packing.Mat, Uᴴ*U=1 → U.det=1 →
      ∃ b : List Bool, b.length ≤ L ∧ ‖D b - U‖ ≤ ε)
    (w : Code (precision ε)) :
    (write w).length ≤ L+2459+2*Nat.log 2 (precision ε) := by
  rw [write_length,size]
  have := optimal h₀ h₁ D L h
  omega

end SU8.WireFormat
