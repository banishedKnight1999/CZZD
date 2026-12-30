import SU8.SearchStage
import SU8.NewtonStart

/-! The first search indexes powers of two. Its output exponent
is at most the public width, independently of the branch tests. -/
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {k : S.Shape → ℕ}

theorem N.index (h : N S a) (g : Linear S k) (e : ∀ i x, a i x ≤ k i) :
    N S (fun i x => Newton.index (a i x)) := by
  apply (N.ite (h.eq (N.const S 0)) (N.const S 0)
    ((h.sub (N.const S 1)).two_pow g (fun i x => (Nat.sub_le _ 1).trans (e i x)))).congr
  intro i x
  cases a i x <;> simp [Newton.index]

theorem test_span (h : Linear S k) {f : Val S (ℕ → Bool)}
    (test : ∀ (v : S.Shape → ℕ) (r : State S) (u : Val (loop S v r) ℕ),
      N (loop S v r) u → B (loop S v r) (fun i x => f i.1 x (u i x))) :
    N S (fun i x => Newton.span (f i x) (k i)) := by
  let u := fun i => Newton.rounds (k i+1)
  let b : Val S ℕ := fun i x =>
    (Newton.search (f i x ∘ Newton.index) (u i) 0 (k i+1)).2
  have v : N S b := by
    apply binary_search (f:=fun i x => f i x ∘ Newton.index) h.succ.value h.succ.rounds
    intro r a e d
    exact test _ r _ (e.index (h.succ.lift _ r) d)
  apply v.index h.succ
  intro i x
  exact (Newton.width _ _ _ _ (Nat.zero_le _)).2.2.1

theorem test_locate (h : Linear S k) {f : Val S (ℕ → Bool)} (j : ℕ)
    (test : ∀ (v : S.Shape → ℕ) (r : State S) (u : Val (loop S v r) ℕ),
      N (loop S v r) u → B (loop S v r) (fun i x => f i.1 x (u i x))) :
    N S (fun i x => Newton.locate (f i x) (k i) j) :=
  binary_search (f:=f) (test_span h test) (Short.const S j)
    (fun r u e _ => test _ r u e)

end SU8.Circuit
