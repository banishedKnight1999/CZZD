import SU8.RootSlots

/-! For an arbitrary nonzero specialization, a finite family of
algebraic registers covers all real roots, including repeated ones.
The extra zero root handles empty slots without a promise on them. -/
open Polynomial SU8.BitCost
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {r s t : Val S ℝ} {p : Val S ℤ[X]} {l k : S.Shape → ℕ}

attribute [local instance] alg
open SU8.RootFamily

open SU8.RootIsolation

open SU8.IsolationDisk
variable {n : ℕ}

def Covers (S : Stage) (r : Val S (ℝ → Prop)) :=
  ∃ s : Finset (Values S), (∀ y ∈ s, A S y) ∧
    ∀ i x a, r i x a → ∃ y ∈ s, y i x = a

theorem Covers.mono {f g : Val S (ℝ → Prop)} (h : Covers S f)
    (e : ∀ i x a, g i x a → f i x a) : Covers S g := by
  obtain ⟨v,u,w⟩ := h
  exact ⟨v,u,fun i x a t => w i x a (e i x a t)⟩

theorem Poly.finite (h : Poly S p) (hn : 1 ≤ n) (b : Linear S l)
    (e : ∀ i x, Data n (l i) (p i x)) :
    Covers S (fun i x y => value (p i x) y = 0) := by
  classical
  obtain ⟨m,t⟩ := (h.ordered b n).bound
  let v : ℕ → Values S := fun j i x => slot n (l i) (p i x) j
  refine ⟨(Finset.range m).image v,?_,?_⟩
  · intro r hr
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
    exact slots h b e hn j
  intro i x y he
  obtain ⟨j,u,w⟩ := slot_hit (e i x) hn he
  exact ⟨v j,Finset.mem_image_of_mem v (Finset.mem_range.mpr (u.trans_le (t i x))),w⟩

theorem Poly.covers (h : Poly S p) (u : ∀ i x, p i x ≠ 0) :
    Covers S (fun i x y => value (p i x) y = 0) := by
  obtain ⟨n,v⟩ := h.degree
  let q : Val S ℤ[X] := fun i x => padDegree (X*p i x) (n+1)
  have hd (i : S.Shape) (x : S.In i) : (X*p i x).natDegree ≤ n+1 := by
    rw [natDegree_mul X_ne_zero (u i x),natDegree_X,add_comm]
    exact Nat.succ_le_succ (v i x)
  have a : Poly S q := h.shift.pad (n+1)
  obtain ⟨C,w⟩ := a.small
  have l := ((Linear.bits S).mul C).succ
  have e (i : S.Shape) (x : S.In i) : Data (n+1) (C*S.bits i+1) (q i x) := by
    have d := padding _ (hd i x) (mul_ne_zero X_ne_zero (u i x))
      (show value (X*p i x) 0 = 0 by simp [value])
    exact ⟨d.1,d.2.1,by omega,fun j => (w i x j).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))⟩
  apply (a.finite (Nat.succ_pos _) l e).mono
  intro i x y g
  exact (padding _ (hd i x) (mul_ne_zero X_ne_zero (u i x))
    (show value (X*p i x) y = 0 by rw [value,eval₂_mul];exact mul_eq_zero_of_right _ g)).2.2

end SU8.Circuit
