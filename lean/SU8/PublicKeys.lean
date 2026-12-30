import SU8.WidthStage

/-! Public sizes are input registers too. A linear bound alone does not provide a register. -/
open SU8.Program SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 1000000

variable {S : Stage} {a b d : Val S ℕ} {c : Val S Bool}
variable {k : S.Shape → ℕ}

theorem Linear.read (j : S.Key) (e : ∀ i x, S.read i x j = k i)
    (h : ∀ i, k i ≤ S.bits i) : Linear S k := by
  have b : ∀ i, k i ≤ 1*S.bits i := by simpa only [one_mul] using h
  exact ⟨⟨1,b⟩,Uniform.reader j (FitsLinear.small (fun _ _ => b _)) e⟩

end SU8.Circuit
