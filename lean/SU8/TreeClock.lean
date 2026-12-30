import SU8.FrameClock

/-! A fixed tree has a quasi-linear cost at every positive word scaling. Nesting a
loop adds a logarithmic factor to its body cost. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.Program
open SU8.BitNetwork (Quasi)
variable {x : Bus} {l : Limits} {P Q : Type}
theorem simple_quasi (k : ℕ) : Quasi (fun n => k*n+1) :=
  (Quasi.linear k).add (Quasi.constant 1)

theorem lower_quasi (hk : 1 ≤ k) (a : Layout P) (t : Program.Tree P) :
    Quasi (fun n => (lower ⟨n,k⟩ a t).fee) := by
  induction t with
  | lit | size | load =>
    apply (simple_quasi k).weaken
    intro n _
    rw [lower];exact le_rfl
  | bin op u v iu iv =>
    apply ((((iu a).add (iv a)).add ((primitive_quasi op).scale hk)).add
      (Quasi.constant 2)).weaken
    intro n _
    simp only [lower,fee_call,Limits.width];omega
  | mux c u v ic iu iv =>
    apply (((((ic a).mul 2).add (iu a)).add (iv a)).add ((simple_quasi k).mul 65)).weaken
    intro n _
    rw [lower];exact choose_fee _ _ _ _
  | «repeat» z m u v f g im iu iv hf hg =>
    have q := relay_quasi k a.slots
    have h := ((((im a).add (iu a)).add (iv a)).add (q.mul 2))
    have b := (((hf a.inside).add (hg a.inside)).add q)
    apply (h.add (b.log.mul k)).weaken
    intro n _
    rw [lower]
    apply (cycle_fee _ _ _ _ _ _ _ _).trans
    rw [Limits.count,mul_assoc];exact le_rfl

end SU8.Board
