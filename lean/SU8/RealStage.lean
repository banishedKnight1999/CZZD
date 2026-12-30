import SU8.Annihilator

/-! Real registers carry an algebraic dependence proof and a
dyadic approximation algorithm. Every requested precision must
be linear in the original input width. -/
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

def Near (r : ℝ) (m : ℤ) (k : ℕ) := |(m:ℝ)/2^k-r| ≤ tick k

def Approx (S : Stage) (r : Val S ℝ) :=
  ∀ k, Linear S k → ∃ z, Z S z ∧ ∀ i x, Near (r i x) (z i x) (k i)

structure A (S : Stage) (r : Val S ℝ) : Prop where
  algebraic : Dependency S r
  dyadic : Approx S r

theorem A.congr (h : A S r) (e : ∀ i x, r i x = s i x) : A S s :=
  (funext fun i => funext (e i) : r = s) ▸ h

theorem Z.real (h : Z S z) : A S (fun i x => (z i x:ℝ)) := by
  refine ⟨Dependency.cast h,fun k e => ⟨_,h.mul e.integer,fun i x => ?_⟩⟩
  unfold Near tick
  push_cast
  rw [mul_div_cancel_right₀ _ (by positivity),sub_self,abs_zero]
  positivity

theorem A.int (S : Stage) (x : ℤ) : A S (fun _ _ => (x:ℝ)) := (Z.const S x).real
theorem A.zero (S : Stage) : A S (fun _ _ => 0) := by simpa using A.int S 0
theorem A.one (S : Stage) : A S (fun _ _ => 1) := by simpa using A.int S 1

theorem A.neg (h : A S r) : A S (fun i x => -r i x) := by
  refine ⟨h.algebraic.neg,fun k e => ?_⟩
  obtain ⟨u,g,v⟩ := h.dyadic k e
  refine ⟨_,g.neg,fun i x => ?_⟩
  simpa only [Near,Int.cast_neg,neg_div,neg_sub_neg,abs_sub_comm] using v i x

theorem Near.sum {a b : ℝ} {u v : ℤ} {k : ℕ}
    (h : Near a u (k+2)) (g : Near b v (k+2)) :
    Near (a+b) (digit (u+v) (k+2) k) k := by
  apply digit_correct
  rw [Int.cast_add,add_div,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add h g).trans ?_)
  unfold tick
  rw [show k+2=k+1+1 by omega,pow_succ _ (k+1)]
  exact le_of_eq (by ring)

theorem A.add (h : A S r) (g : A S s) : A S (fun i x => r i x+s i x) := by
  refine ⟨h.algebraic.add g.algebraic,fun k e => ?_⟩
  have u := e.add (Linear.const S 2)
  obtain ⟨a,ha,q⟩ := h.dyadic _ u
  obtain ⟨b,hb,w⟩ := g.dyadic _ u
  exact ⟨_,(ha.add hb).digit u e,fun i x => (q i x).sum (w i x)⟩

theorem A.sub (h : A S r) (g : A S s) : A S (fun i x => r i x-s i x) :=
  (h.add g.neg).congr fun _ _ => (sub_eq_add_neg _ _).symm

theorem Dependency.bound (h : Dependency S r) :
    ∃ k, Linear S k ∧ ∀ i x, |r i x| ≤ 2^(k i) := by
  obtain ⟨C,e⟩ := h.height
  refine ⟨_,((Linear.bits S).mul C).succ,fun i x => ?_⟩
  obtain ⟨_,a⟩ := e i x
  have b := root_size a
  have w : 1 ≤ (2:ℝ)^(C*S.bits i) := one_le_pow₀ (by norm_num)
  rw [pow_succ];linarith

theorem A.ite (e : B S c) (h : A S r) (g : A S s) :
    A S (fun i x => if c i x then r i x else s i x) := by
  have d := e.asNat.cast.real.algebraic
  have a := e.not.asNat.cast.real.algebraic
  constructor
  · convert (d.mul h.algebraic).add (a.mul g.algebraic) using 1
    funext i x;cases c i x <;> simp
  intro k v
  obtain ⟨u,w,y⟩ := h.dyadic k v
  obtain ⟨u',w',y'⟩ := g.dyadic k v
  refine ⟨_,Z.ite e w w',fun i x => ?_⟩
  dsimp only
  split
  · exact y i x
  · exact y' i x

end SU8.Circuit
