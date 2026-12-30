import SU8.FixedPrograms

/-! Width and cost bounds for operations on natural numbers. -/
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

theorem N.congr (h : N S a) (e : ∀ i x, a i x = b i x) : N S b :=
  (funext fun i => funext (e i) : a = b) ▸ h

theorem B.congr (h : B S c) (e : ∀ i x, c i x = d i x) : B S d :=
  (funext fun i => funext (e i) : c = d) ▸ h

theorem N.public (S : Stage) (f : S.Shape → ℕ) {C : ℕ}
    (p : Uniform S (fun i _ => f i))
    (h : ∀ i, f i < 2^(C*S.bits i)) : N S (fun i _ => f i) := by
  refine ⟨⟨C+1,by omega,fun i x => (h i).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))⟩,Can.free ?_,p⟩
  intro i;exact word.mpr (number _ _)

theorem N.const (S : Stage) (r : ℕ) : N S (fun _ _ => r) :=
  public S _ (C:=r+1) (Uniform.lit S r) fun i => (Nat.lt_two_pow_self (n:=r)).trans_le
    (Nat.pow_le_pow_right (by decide) ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (S.pos i))))

theorem N.common (h : N S a) (g : N S b) :
    ∃ C, 1 ≤ C ∧ ∀ i, Fits (C*S.bits i) (a i) ∧ Fits (C*S.bits i) (b i) := by
  obtain ⟨A,ha,u⟩ := h.width
  obtain ⟨D,hd,v⟩ := g.width
  exact ⟨A+D,by omega,fun i => ⟨(u i).mono (Nat.mul_le_mul_right _ (by omega)),
    (v i).mono (Nat.mul_le_mul_right _ (by omega))⟩⟩

theorem N.binary (h : N S a) (g : N S b) (f : ℕ → ℕ → ℕ)
    (o : Program.Op) (eo : ∀ u v, o.act u v = f u v) {price : ℕ → ℕ}
    (hc : Quasi price)
    (e : ∀ {I : Type} {s : Bank I} {x y : I → ℕ} {n : ℕ}, 1 ≤ n →
      Word s x → Word s y → Fits n x → Fits n y →
      ∃ t, Run s (price n) t ∧ Word t (fun j => f (x j) (y j)))
    (r : ∀ {x y n : ℕ}, 1 ≤ n → x < 2^n → y < 2^n → f x y < 2^(n+n)) :
    N S (fun i x => f (a i x) (b i x)) := by
  obtain ⟨C,hC,w⟩ := h.common g
  have p (i : S.Shape) : 1 ≤ C*S.bits i := Nat.mul_pos hC (S.pos i)
  have w' : FitsLinear S (fun i x => f (a i x) (b i x)) := by
    refine ⟨C+C,by omega,fun i x => ?_⟩
    rw [add_mul]
    exact r (p i) ((w i).1 x) ((w i).2 x)
  refine ⟨w',?_,h.program.bin g.program o w' (fun _ _ => eo _ _)⟩
  apply (h.build.both g.build).then_run (hc.scale hC)
  intro i s d
  obtain ⟨q,l⟩ := join.mp d
  obtain ⟨t,v,u⟩ := e (p i) (word.mp q) (word.mp l) (w i).1 (w i).2
  exact ⟨t,v,word.mpr u⟩

theorem N.add (h : N S a) (g : N S b) : N S (fun i x => a i x+b i x) := by
  apply h.binary g (· + ·) .plus (fun _ _ => rfl) (Quasi.linear 10) (fun _ => BitNetwork.add)
  intro x y n hn hx hy
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) (show n+1 ≤ n+n by omega))
  rw [pow_succ];omega

theorem N.sub (h : N S a) (g : N S b) : N S (fun i x => a i x-b i x) := by
  apply h.binary g (· - ·) .sub (fun _ _ => rfl) (Quasi.linear 14)
  · intro I s x y n _ a b c d
    obtain ⟨t,e,r,_⟩ := subtract a b c d
    exact ⟨t,e,r⟩
  · intro x y n _ hx _
    exact ((Nat.sub_le _ _).trans_lt hx).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem N.mul (h : N S a) (g : N S b) : N S (fun i x => a i x*b i x) := by
  apply h.binary g (· * ·) .mul (fun _ _ => rfl) Quasi.fast_prod (fun hn => product hn)
  intro x y n _ hx hy
  rw [pow_add];exact Nat.mul_lt_mul'' hx hy

theorem N.div (h : N S a) (g : N S b) : N S (fun i x => a i x/b i x) := by
  apply h.binary g (· / ·) .div (fun _ _ => rfl) Quasi.division (fun hn => divide_word hn)
  intro x y n _ hx _
  exact ((Nat.div_le_self _ _).trans_lt hx).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem N.mod (h : N S a) (g : N S b) : N S (fun i x => a i x%b i x) :=
  (h.sub (g.mul (h.div g))).congr fun _ _ => Nat.mod_eq_sub_mul_div.symm

end SU8.Circuit
