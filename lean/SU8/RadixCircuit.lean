import SU8.ResidueCircuit

/-! Build both recursive transforms once. Each coefficient in
their two output halves then takes at most 135(n+3) gates. -/
open SU8.BinaryTransform
namespace SU8.BitNetwork
set_option maxHeartbeats 1050000
set_option maxRecDepth 8500

variable {I : Type} {s t : Bank I} {n k r j : ℕ}

variable {a b f : I → ℕ → Mod n}

theorem butterfly_cost (hn : 0 < n) (r : ℕ) (ha : Array s (2^k) a)
    (hb : Array s (2^k) b) (hj : j < 2^(k+1)) :
    ∃ t, Run s (135*(n+3)) t ∧
      Residue t (fun x => butterfly k (2^r) (a x) (b x) j) := by
  by_cases h : j < 2^k
  · obtain ⟨u,hu,c⟩ := turn_bits (a:=fun x => b x j) hn (hb j h) (r*j)
    obtain ⟨v,hv,d⟩ := residue_add (a:=fun x => a x j) ((ha j h).mono hu) c
    exact ⟨v,(hu.seq hv).pad (by omega),by simpa only [butterfly,if_pos h,pow_mul] using d⟩
  · have e : j-2^k < 2^k := by rw [pow_succ] at hj;omega
    obtain ⟨u,hu,c⟩ := turn_bits (a:=fun x => b x (j-2^k)) hn (hb _ e) (r*(j-2^k))
    obtain ⟨v,hv,d⟩ := residue_sub (a:=fun x => a x (j-2^k)) ((ha _ e).mono hu) c
    exact ⟨v,(hu.seq hv).pad (by omega),by simpa only [butterfly,if_neg h,pow_mul] using d⟩

def radixCost (n k : ℕ) := 2^k*k*(135*(n+3))

theorem transform_cost (hn : 0 < n) (r : ℕ) (h : Array s (2^k) f) :
    ∃ t, Run s (radixCost n k) t ∧
      Array t (2^k) (fun x => fft k (2^r) (f x)) := by
  induction k generalizing r f s with
  | zero => exact ⟨s,(Run.skip _).pad (Nat.zero_le _),h⟩
  | succ k ih =>
    have a : Array s (2^k) (fun x => evens (f x)) := by
      intro i hi;exact h (2*i) (by rw [pow_succ];omega)
    have b : Array s (2^k) (fun x => odds (f x)) := by
      intro i hi;exact h (2*i+1) (by rw [pow_succ];omega)
    obtain ⟨u,hu,c⟩ := ih (r*2) a
    obtain ⟨v,hv,d⟩ := ih (f:=fun x => odds (f x)) (r*2) (b.mono hu)
    have k₀ : 2^(r*2) = ((2^r:Mod n))^2 := pow_mul _ _ _
    rw [k₀] at c d
    let g := fun x => fft (k+1) (2^r) (f x)
    have hg : ∃ t, Run v (2^(k+1)*(135*(n+3))) t ∧ Array t (2^(k+1)) g := by
      apply vector
      intro i hi y hy
      exact butterfly_cost (a:=fun x => fft k ((2^r:Mod n)^2) (evens (f x)))
        (b:=fun x => fft k ((2^r:Mod n)^2) (odds (f x)))
        hn r (c.mono (hv.seq hy)) (d.mono hy) hi
    obtain ⟨t,ht,a⟩ := hg
    refine ⟨t,((hu.seq hv).seq ht).pad ?_,a⟩
    unfold radixCost
    rw [pow_succ]
    exact le_of_eq (by ring)

end SU8.BitNetwork
