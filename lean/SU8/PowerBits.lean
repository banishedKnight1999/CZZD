import SU8.Prices

/-! Decoding an index bounded by the register width. Only the
logarithmically many low bits participate in each comparison. -/
open SU8.Division SU8.BitCost
namespace SU8.BitNetwork
set_option maxHeartbeats 950000

variable {I : Type} {s t : Bank I} {a b : I → ℕ} {c : Wire I} {n m : ℕ}

theorem equality (hn : 1 ≤ n) (ha : Word s a) (hb : Word s b) (fa : Fits n a) (fb : Fits n b) :
    ∃ t, Run s (29*n) t ∧ Has t (fun x => decide (a x = b x)) := by
  obtain ⟨u,e,l⟩ := le ha hb fa fb
  obtain ⟨v,g,r⟩ := le (hb.mono e) (ha.mono e) fb fa
  obtain ⟨t,h,p⟩ := gate (l.mono g) r (· && ·)
  refine ⟨t,((e.seq g).seq h).pad (by omega),?_⟩
  convert p using 1
  funext x;apply Bool.eq_iff_iff.mpr;simp [le_antisymm_iff]

theorem power (ha : Word s a) (h : ∀ x, a x < n) :
    ∃ t, Run s (n*(29*rounds n)) t ∧ Word t (fun x => 2^(a x)) := by
  have h₁ : n < 2^(rounds n) := Nat.lt_pow_succ_log_self (by decide) n
  let f := fun x => 2^(a x)
  have w : Fits n f := fun x => Nat.pow_lt_pow_right (by decide) (h x)
  let P (u : Bank I) (j : ℕ) := ∀ i, i < j → Has u (Bit f i)
  have p : ∃ t, Run s (n*(29*rounds n)) t ∧ P t n := by
    apply repeat_bank
    · intro i hi;omega
    intro t j hj e b
    obtain ⟨u,d,v⟩ := equality (show 1 ≤ rounds n by unfold rounds;omega)
      (ha.mono e) (number t j) (fun x => (h x).trans h₁) (fun _ => hj.trans h₁)
    refine ⟨u,d,?_⟩
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|lt
    · convert v using 1
      funext x;simp [Bit,f,Nat.testBit_two_pow,eq_comm]
    · exact (b i lt).mono d
  obtain ⟨t,d,v⟩ := p
  exact ⟨t,d,fun i => if e : i < n then v i e else w.high (le_of_not_gt e) t⟩

theorem Quasi.power : Quasi (fun n => n*(29*rounds n)) :=
  (Quasi.log (Quasi.linear 29)).weaken fun _ _ => le_of_eq (by ac_rfl)

end SU8.BitNetwork
