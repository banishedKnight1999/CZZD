import SU8.AlgebraicRoots

/-! Positive square roots and exact rounding. One coarse
approximation and two exact comparisons suffice for floor. -/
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

theorem Covers.power (h : A S r) (n : ℕ) (e : 0 < n) :
    Covers S (fun i x y => y^n = r i x) := by
  let c : Fin n → Values S := fun j => if j = ⟨0,e⟩ then -r else 0
  have g (j : Fin n) : A S (c j) := by unfold c;split;exact h.neg;exact A.zero S
  apply (Covers.monic c g).mono
  intro i x y v
  rw [monicAt,Finset.sum_eq_single (⟨0,e⟩ : Fin n)]
  · simp [c,v]
  · intro j _ hj
    simp [c,hj]
  · simp

theorem A.sqrt (h : A S r) : A S (fun i x => Real.sqrt (r i x)) := by
  let u := fun i x => Max.max (r i x) 0
  have g := h.max (A.zero S)
  let R : Val S (ℝ → Prop) := fun i x y => 0 ≤ y ∧ y^2 = u i x
  have a : Covers S R := (Covers.power g 2 (by decide)).mono fun _ _ _ q => q.2
  haveI : ∀ i x y, Decidable (R i x y) := fun _ _ _ => inferInstanceAs (Decidable (_ ∧ _))
  apply a.first
  · intro v b
    apply (((A.zero S).le b).and ((b.pow 2).eq g)).congr
    intro i x;apply Bool.eq_iff_iff.mpr;simp [R,u]
  intro i x y
  have v : Real.sqrt (r i x) = Real.sqrt (u i x) := by
    unfold u
    rcases le_total 0 (r i x) with w|w
    · rw [max_eq_left w]
    · rw [max_eq_right w,Real.sqrt_eq_zero_of_nonpos w,Real.sqrt_zero]
  rw [v]
  constructor
  · rintro ⟨w,b⟩
    exact (Real.sqrt_eq_iff_mul_self_eq (le_max_right _ _) w).mpr (by rw [← sq];exact b.symm) |>.symm
  · rintro rfl
    exact ⟨Real.sqrt_nonneg _,Real.sq_sqrt (le_max_right _ _)⟩

theorem floor_local {x : ℝ} {m : ℤ} (h : |(m:ℝ)-x| ≤ 1) :
    (if x < (m:ℝ) then m-1 else if (m:ℝ)+1 ≤ x then m+1 else m) = ⌊x⌋ := by
  obtain ⟨a,b⟩ := abs_le.mp h
  symm
  apply Int.floor_eq_iff.mpr
  split_ifs <;> push_cast <;> constructor <;> linarith

theorem A.floor (h : A S r) : Z S (fun i x => ⌊r i x⌋) := by
  obtain ⟨m,g,e⟩ := h.dyadic _ (Linear.const S 0)
  have a := Z.const S 1
  apply (Z.ite (h.lt g.real) (g.sub a) (Z.ite ((g.real.add (A.one S)).le h) (g.add a) g)).congr
  intro i x
  simp only [decide_eq_true_eq]
  exact floor_local (by simpa [Near,tick] using e i x)

theorem A.ceil (h : A S r) : Z S (fun i x => ⌈r i x⌉) :=
  h.neg.floor.neg.congr fun _ _ => by rw [Int.floor_neg,neg_neg]

end SU8.Circuit
