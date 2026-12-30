import SU8.Refinement
import SU8.RecoverySign

/-! Scan rational root approximations. Neither the reduced real roots
nor the desired index are arguments of select. -/
open SU8.Compiler SU8.Refinement SU8.RootFamily SU8.BitCost SU8.PaperTests
open SU8.ReducedTransfer SU8.Algorithm Polynomial
namespace SU8.RootScan
set_option maxHeartbeats 1000000
abbrev Stream := ℕ → ℚ

def passes (k C v : ℕ) (f : ℤ[X]) (u : Stream) : Bool :=
  decide (result k C v f u = some 1)

def select (k C v : ℕ) (f : ℤ[X]) (l : List Stream) :=
  l.find? (passes k C v f)

def cost (A e n G k C v : ℕ) (f : ℤ[X]) (l : List Stream) :=
  scanBill (passes k C v f) (Refinement.bill A e n G k C v f) l

def factor (A e n G k C : ℕ) :=
  294*Doubling.constant A e n G (RationalDecision.target k C)

variable {k C v : ℕ} {p f : ℤ[X]} {l : List Stream} {a : Equations}
variable {V : SU8.Proxy.M 7} {s : Source} {c z : ℝ}

theorem price (A e n G k C : ℕ) (hv : 1 ≤ v) (f : ℤ[X]) (hl : l.length ≤ 294) :
    cost A e n G k C v f l ≤ fast (factor A e n G k C) (e+1) v := by
  refine (Doubling.pay _ _ _).trans ((sum_cap
    (fun u _ => Refinement.cost A e n G k C hv f u)).trans ?_)
  exact (Nat.mul_le_mul_right _ hl).trans (le_of_eq (by unfold fast factor;ring))

theorem transfer {r : List ℝ} (b : Stream → Bool) (ok : ℝ → Prop)
    (links : List.Forall₂ Accurate l r) (sorted : r.Pairwise (· < ·))
    (mem : z ∈ r) (pass : ok z) (least : ∀ y ∈ r, ok y → z ≤ y)
    (test : ∀ y ∈ r, ∀ u, Accurate u y → (b u = true ↔ ok y)) :
    ∃ u, l.find? b = some u ∧ Accurate u z := by
  induction links with
  | nil => simp at mem
  | @cons u y l r hu _ ih =>
    obtain ⟨hf,ht⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp mem with rfl|hm
    · exact ⟨u,List.find?_cons_of_pos ((test _ (by simp) _ hu).mpr pass),hu⟩
    · have hn : ¬ b u = true := fun e => not_le.mpr (hf z hm)
        (least y (by simp) ((test y (by simp) u hu).mp e))
      rw [List.find?_cons_of_neg hn]
      exact ih ht hm (fun x hx => least x (List.mem_cons_of_mem _ hx))
        (fun x hx => test x (List.mem_cons_of_mem _ hx))

structure Inputs (a : Equations) (s : Source) (p f : ℤ[X]) (k v : ℕ) : Prop where
  degree : p.natDegree = 294
  roots : ∀ y ∈ queue s, value p y = 0
  order : f.natDegree < k
  sign : ∀ y, 0 < value f y ↔ 0 < eval y (residual a)
  width : small p v ∧ small f v

theorem ordered (h : Agrees s) (m : s.branches) (a₀ : Coherent a s c)
    (fr : ∀ y ∈ queue s, PhysicalRoot V y ↔ Pair a y) (hz : First V s z)
    (input : Inputs a s p f k v) (hv : 1 ≤ v) (C₀ : Calibrated 294 k C)
    (links : List.Forall₂ Accurate l (queue s)) :
    l.length ≤ 294 ∧ ∃ u, select k C v f l = some u ∧ Accurate u z := by
  constructor
  · rw [links.length_eq,queue,Finset.length_sort]
    exact root_count (real_factors (h.factors (h.orders m)))
  · refine transfer _ (PhysicalRoot V) links (Finset.sort_sorted_lt _) ((in_queue h m z).mpr hz.1)
      hz.2.1 (fun y hy => hz.2.2 y ((in_queue h m _).mp hy)) ?_
    intro y hy u hu
    have hp : p ≠ 0 := by
      intro he
      have e := input.degree
      rw [he,natDegree_zero] at e
      contradiction
    obtain ⟨j,hj,eq,_⟩ := correct C₀ input.degree hp (input.roots y hy) input.order hv
      input.width.1 input.width.2 hu
    rw [passes,decide_eq_true_eq,hj,Option.some.injEq,eq.1,input.sign,accepts h m a₀ hy (fr y hy)]

end SU8.RootScan
