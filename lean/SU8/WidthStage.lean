import SU8.RegisterLoops
import SU8.PowerBits

/-! Public size bounds and binary powers with a variable exponent. -/
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

structure Linear (S : Stage) (k : S.Shape → ℕ) : Prop where
  bound : ∃ C, ∀ i, k i ≤ C*S.bits i
  program : Uniform S (fun i _ => k i)

variable {k l : S.Shape → ℕ}

theorem Linear.const (S : Stage) (k : ℕ) : Linear S (fun _ => k) :=
  ⟨⟨k,fun i => Nat.le_mul_of_pos_right _ (S.pos i)⟩,Uniform.lit S k⟩

theorem Linear.bits (S : Stage) : Linear S S.bits := ⟨⟨1,fun _ => by simp⟩,Uniform.size S⟩

theorem Linear.add (h : Linear S k) (g : Linear S l) : Linear S (fun i => k i+l i) := by
  obtain ⟨C,u⟩ := h.bound
  obtain ⟨D,v⟩ := g.bound
  have e (i : S.Shape) : k i+l i ≤ (C+D)*S.bits i := by
    rw [add_mul];exact Nat.add_le_add (u i) (v i)
  exact ⟨⟨_,e⟩,h.program.bin g.program .plus (FitsLinear.small (fun _ _ => e _))
    (fun _ _ => rfl)⟩

theorem Linear.mul (h : Linear S k) (d : ℕ) : Linear S (fun i => d*k i) := by
  obtain ⟨C,u⟩ := h.bound
  have e (i : S.Shape) : d*k i ≤ d*C*S.bits i := by
    rw [mul_assoc];exact Nat.mul_le_mul_left _ (u i)
  exact ⟨⟨_,e⟩,(Uniform.lit S d).bin h.program .mul
    (FitsLinear.small (fun _ _ => e _)) (fun _ _ => rfl)⟩

theorem Linear.right (h : Linear S k) (d : ℕ) : Linear S (fun i => k i*d) :=
  by simpa only [mul_comm d] using h.mul d

theorem Linear.succ (h : Linear S k) : Linear S (fun i => k i+1) := h.add (const S 1)

theorem Linear.value (h : Linear S k) : N S (fun i _ => k i) := by
  obtain ⟨C,u⟩ := h.bound
  exact N.public S _ (C:=C) h.program fun i => (u i).trans_lt Nat.lt_two_pow_self

theorem Linear.logs (h : Linear S k) (d : ℕ) :
    Uniform S (fun i _ => Nat.log 2 (k i)+d) := by
  obtain ⟨C,u⟩ := h.bound
  have e (i : S.Shape) := (Nat.log_le_self 2 (k i)).trans (u i)
  have g : Uniform S (fun i _ => Nat.log 2 (k i)) :=
    h.program.bin h.program .log (FitsLinear.small (fun _ _ => e _)) (fun _ _ => rfl)
  apply g.bin (Uniform.lit S d) .plus _ (fun _ _ => rfl)
  apply FitsLinear.small (C:=C+d)
  intro i x
  rw [add_mul]
  exact Nat.add_le_add (e i) (Nat.le_mul_of_pos_right _ (S.pos i))

theorem Linear.rounds (h : Linear S k) : Short S (fun i => Division.rounds (k i)) := by
  obtain ⟨C,u⟩ := h.bound
  refine ⟨⟨Nat.log 2 (C+1)+2,fun i => ?_⟩,h.logs 1⟩
  have p := BitCost.log_scale (show 1 ≤ C+1 by omega) (S.pos i)
  exact le_trans (Nat.succ_le_succ (Nat.log_mono_right
    ((u i).trans (Nat.mul_le_mul_right _ (Nat.le_succ C))))) p

theorem Linear.lift (h : Linear S k) (v : S.Shape → ℕ) (r : State S) :
    Linear (loop S v r) (fun j => k j.1) := by
  obtain ⟨C,u⟩ := h.bound
  exact ⟨⟨C,fun j => u j.1⟩,h.program.lift v r⟩

theorem N.two_pow (h : N S a) (g : Linear S k) (e : ∀ i x, a i x ≤ k i) :
    N S (fun i x => 2^(a i x)) := by
  obtain ⟨C,b⟩ := g.bound
  have t (i : S.Shape) (x : S.In i) : a i x < (C+1)*S.bits i := by
    have p := S.pos i
    have q := (e i x).trans (b i)
    rw [add_mul];omega
  have w : FitsLinear S (fun i x => 2^(a i x)) :=
    ⟨C+1,by omega,fun i x => Nat.pow_lt_pow_right (by decide) (t i x)⟩
  refine ⟨w,?_,h.program.bin h.program .exp w (fun _ _ => rfl)⟩
  apply h.build.then_run (Quasi.power.scale (show 1 ≤ C+1 by omega))
  intro i s u
  obtain ⟨v,d,f⟩ := power (word.mp u) (t i)
  exact ⟨v,d,word.mpr f⟩

theorem Linear.pow (h : Linear S k) : N S (fun i _ => 2^(k i)) :=
  h.value.two_pow h (fun _ _ => le_rfl)

theorem Linear.integer (h : Linear S k) : Z S (fun i _ => 2^(k i)) :=
  h.pow.cast.congr (fun _ _ => by simp)

end SU8.Circuit
