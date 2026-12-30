import SU8.ConvolutionCircuit

/-! A balanced tree forms the weighted limb sum. Each level
charges an adder for the actual width of its partial sums. -/
open Finset
open SU8.BinaryTransform
namespace SU8.BitNetwork
set_option maxHeartbeats 1050000
set_option maxRecDepth 8500

variable {I : Type} {s t : Bank I} {n k r j : ℕ}

theorem join_halves (b k : ℕ) (f : ℕ → ℕ) :
    assemble b (2^(k+1)) f = assemble b (2^k) f +
      2^(b*2^k) * assemble b (2^k) (fun i => f (2^k+i)) := by
  rw [assemble,pow_succ,mul_two,sum_range_add,assemble,assemble,mul_sum]
  congr 1
  exact sum_congr rfl (fun i _ => by rw [mul_add b,pow_add];ring)

def room (w b k : ℕ) := 2^k*(w+b+1)

theorem room_le (w b k : ℕ) :
    room w b k + b*2^k + 1 ≤ room w b (k+1) := by
  have h : 0 < (2:ℕ)^k := by positivity
  unfold room;rw [pow_succ];nlinarith

theorem Fits.shl {a : I → ℕ} (h : Fits n a) (m : ℕ) :
    Fits (n+m) (fun x => 2^m*a x) := by
  intro x
  rw [Nat.add_comm n m,pow_add]
  exact Nat.mul_lt_mul_of_pos_left (h x) (by positivity)

def sumCost (w b k : ℕ) := 2^k*k*(10*(w+b+1))

theorem assembly (b w k : ℕ) {f : I → ℕ → ℕ} (h : Block s (2^k) f)
    (hf : ∀ i, i < 2^k → Fits w (fun x => f x i)) :
    Fits (room w b k) (fun x => assemble b (2^k) (f x)) ∧
    ∃ t, Run s (sumCost w b k) t ∧ Word t (fun x => assemble b (2^k) (f x)) := by
  induction k generalizing f s with
  | zero =>
    have e : (fun x => assemble b (2^0) (f x)) = fun x => f x 0 := by
      funext x;simp [assemble]
    rw [e]
    exact ⟨(hf 0 (by decide)).mono (by unfold room;simp;omega),s,(Run.skip _).pad (Nat.zero_le _),
      h 0 (by decide)⟩
  | succ k ih =>
    have l {i : ℕ} (e : i < 2^k) : i < 2^(k+1) := by rw [pow_succ];omega
    have r {i : ℕ} (e : i < 2^k) : 2^k+i < 2^(k+1) := by rw [pow_succ];omega
    obtain ⟨a,u,hu,p⟩ := ih (f:=f) (s:=s) (fun i e => h i (l e)) (fun i e => hf i (l e))
    obtain ⟨c,v,hv,q⟩ := ih (f:=fun x i => f x (2^k+i)) (s:=u)
      (fun i e => (h _ (r e)).mono hu) (fun i e => hf _ (r e))
    have h₀ := a.mono (Nat.le_add_right _ (b*2^k))
    have h₁ := c.shl (b*2^k)
    have e : (fun x => assemble b (2^(k+1)) (f x)) =
        fun x => assemble b (2^k) (f x) +
          2^(b*2^k) * assemble b (2^k) (fun i => f x (2^k+i)) :=
      funext (fun _ => join_halves _ _ _)
    rw [e]
    obtain ⟨t,ht,g⟩ := add (p.mono hv) (q.up _) h₀ h₁
    refine ⟨(h₀.add h₁).mono (room_le _ _ _),t,((hu.seq hv).seq ht).pad ?_,g⟩
    unfold sumCost room
    rw [pow_succ]
    nlinarith [show 0 < (2:ℕ)^k by positivity]

end SU8.BitNetwork
