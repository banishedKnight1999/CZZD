import SU8.Stage

/-! Basic register expressions. The coefficient in the word width may be increased
without changing a computed value. -/
open SU8.Program SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 1000000

variable {S : Stage} {a b d : Val S ℕ} {c : Val S Bool}
theorem FitsLinear.tiny (a : Val S ℕ) (h : ∀ i x, a i x ≤ 1) : FitsLinear S a := by
  refine ⟨1,le_rfl,fun i x => ?_⟩
  rw [one_mul]
  exact (h i x).trans_lt (Nat.one_lt_two_pow (Nat.ne_of_gt (S.pos i)))

theorem FitsLinear.small {a : Val S ℕ} {C : ℕ}
    (h : ∀ i x, a i x ≤ C*S.bits i) : FitsLinear S a := by
  refine ⟨C+1,by omega,fun i x => ?_⟩
  exact (h i x).trans_lt ((Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))))

theorem Uniform.congr (h : Uniform S a) (e : ∀ i x, a i x = b i x) : Uniform S b :=
  (funext fun i => funext (e i) : a = b) ▸ h

theorem Uniform.reader (p : S.Key) (w : FitsLinear S a)
    (e : ∀ i x, S.read i x p = a i x) : Uniform S a := by
  obtain ⟨C,_,b⟩ := w
  refine ⟨.load p,C,fun i x k hk => ?_⟩
  rw [Tree.eval,e]
  exact Limits.fix ((b i).mono (Nat.mul_le_mul_right (S.bits i) hk) x)

theorem Uniform.lit (S : Stage) (v : ℕ) : Uniform S (fun _ _ => v) := by
  refine ⟨.lit v,v,fun i x k hk => ?_⟩
  rw [Tree.eval]
  exact Limits.fix ((hk.trans (Nat.le_mul_of_pos_right _ (S.pos i))).trans_lt Nat.lt_two_pow_self)

theorem Uniform.size (S : Stage) : Uniform S (fun i _ => S.bits i) := by
  refine ⟨.size,1,fun i x k hk => ?_⟩
  rw [Tree.eval]
  exact Limits.fix ((Nat.le_mul_of_pos_left (S.bits i) hk).trans_lt Nat.lt_two_pow_self)

theorem Uniform.bin (ha : Uniform S a) (hb : Uniform S b) (o : Op)
    (hd : FitsLinear S d) (e : ∀ i x, o.act (a i x) (b i x) = d i x) :
    Uniform S d := by
  obtain ⟨f,A,h⟩ := ha
  obtain ⟨g,B,l⟩ := hb
  obtain ⟨C,_,w⟩ := hd
  refine ⟨.bin o f g,A+B+C,fun i x k hk => ?_⟩
  rw [Tree.eval,h _ _ _ (by omega),l _ _ _ (by omega)]
  apply Eq.trans _ (e i x)
  apply Op.agrees
  rw [e]
  exact (w i).mono (Nat.mul_le_mul_right (S.bits i) (show C ≤ k by omega)) x

theorem Uniform.mux (hc : Uniform S (fun i x => (c i x).toNat))
    (ha : Uniform S a) (hb : Uniform S b) :
    Uniform S (fun i x => if c i x then a i x else b i x) := by
  obtain ⟨f,A,h⟩ := ha
  obtain ⟨g,B,l⟩ := hb
  obtain ⟨r,C,u⟩ := hc
  refine ⟨.mux r f g,A+B+C,fun i x k hk => ?_⟩
  rw [Tree.eval,h _ _ _ (by omega),l _ _ _ (by omega),u _ _ _ (by omega)]
  dsimp only
  cases c i x <;> rfl

end SU8.Circuit
