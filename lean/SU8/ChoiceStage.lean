import SU8.NaturalStage

/-! Branches, comparisons and binary tests. -/
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

theorem B.public (S : Stage) (f : S.Shape → Bool)
    (u : Uniform S (fun i _ => (f i).toNat)) : B S (fun i _ => f i) :=
  ⟨Can.free (fun _ => flag.mpr (constant _ _)),u⟩

theorem B.const (S : Stage) (v : Bool) : B S (fun _ _ => v) :=
  public S (fun _ => v) (Uniform.lit S _)

theorem flag_width (c : Val S Bool) : FitsLinear S (fun i x => (c i x).toNat) :=
  FitsLinear.tiny _ (by intro i x;cases c i x <;> decide)

theorem B.binary (h : B S c) (g : B S d) (f : Bool → Bool → Bool) :
    B S (fun i x => f (c i x) (d i x)) := by
  refine ⟨?_, h.program.bin g.program (.table (Net.truth f)) (flag_width _) ?_⟩
  · apply (h.build.both g.build).then_run (Quasi.constant 1)
    intro i s e
    obtain ⟨t,l,r⟩ := gate (flag.mp (join.mp e).1) (flag.mp (join.mp e).2) f
    exact ⟨t,l,flag.mpr r⟩
  intro i x
  dsimp only
  cases c i x <;> cases d i x <;> rfl

theorem B.and (h : B S c) (g : B S d) : B S (fun i x => c i x && d i x) :=
  h.binary g (· && ·)

theorem B.or (h : B S c) (g : B S d) : B S (fun i x => c i x || d i x) :=
  h.binary g (· || ·)

theorem B.not (h : B S c) : B S (fun i x => !c i x) := h.binary h (fun x _ => !x)

theorem B.ite {e : Val S Bool} (h : B S c) (g : B S d) (k : B S e) :
    B S (fun i x => if c i x then d i x else e i x) := by
  apply ((h.and g).or (h.not.and k)).congr
  intro i x
  cases c i x <;> simp

theorem N.le (h : N S a) (g : N S b) : B S (fun i x => decide (a i x ≤ b i x)) := by
  obtain ⟨C,hC,w⟩ := h.common g
  refine ⟨?_, h.program.bin g.program .le (flag_width _) (fun _ _ => rfl)⟩
  apply (h.build.both g.build).then_run ((Quasi.linear 14).scale hC)
  intro i s d
  obtain ⟨q,l⟩ := join.mp d
  obtain ⟨t,v,u⟩ := BitNetwork.le (word.mp q) (word.mp l) (w i).1 (w i).2
  exact ⟨t,v,flag.mpr u⟩

theorem N.lt (h : N S a) (g : N S b) : B S (fun i x => decide (a i x < b i x)) :=
  (g.le h).not.congr (fun _ _ => by apply Bool.eq_iff_iff.mpr;simp)

theorem N.eq (h : N S a) (g : N S b) : B S (fun i x => decide (a i x = b i x)) :=
  ((h.le g).and (g.le h)).congr (fun _ _ => by apply Bool.eq_iff_iff.mpr;simp [le_antisymm_iff])

theorem N.ite (d : B S c) (h : N S a) (g : N S b) :
    N S (fun i x => if c i x then a i x else b i x) := by
  obtain ⟨C,hC,w⟩ := h.common g
  refine ⟨⟨C,hC,fun i => (w i).1.select (w i).2 (c i)⟩,?_,Uniform.mux (c:=c) d.program h.program g.program⟩
  apply (d.build.both (h.build.both g.build)).then_run ((Quasi.linear 3).scale hC)
  intro i s e
  obtain ⟨q,l⟩ := join.mp e
  obtain ⟨t,v,u⟩ := select (flag.mp q) (word.mp (join.mp l).1)
    (word.mp (join.mp l).2) (w i).1 (w i).2
  rw [mul_comm] at v
  exact ⟨t,v,word.mpr u⟩

theorem B.asNat (h : B S c) : N S (fun i x => (c i x).toNat) :=
  (N.ite h (N.const S 1) (N.const S 0)).congr (fun i x => by cases c i x <;> rfl)

theorem N.testBit (h : N S a) (j : ℕ) :
    B S (fun i x => (a i x).testBit j) := by
  apply (((h.div (N.const S (2^j))).mod (N.const S 2)).eq (N.const S 1)).congr
  intro i x
  simp [Nat.testBit_to_div_mod]

theorem N.pow (h : N S a) (k : ℕ) : N S (fun i x => a i x^k) := by
  induction k with
  | zero => simpa using N.const S 1
  | succ k ih => simpa only [pow_succ] using ih.mul h

end SU8.Circuit
