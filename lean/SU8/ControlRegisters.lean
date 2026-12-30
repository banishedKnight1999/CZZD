import SU8.BitGenerator

/-! The register invariant is preserved by loop counters and lexical scope. The
comparison charge includes both operands and the subtraction pass. -/
open SU8.Generator
namespace SU8.IndexBits
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {a b d t : Digits} {k n x y : ℕ} {i j : Bool}
variable {K : Type} {r : K → ℕ} {s : K → Digits}

def Env (r : K → ℕ) (s : K → Digits) := ∀ i, Holds (r i) (s i)

theorem Env.bind (h : Env r s) (j : ℕ) : Env (push r j) (IndexBits.bind s j) := by
  rintro (_|i)
  · exact code_spec _
  exact h i

theorem Env.read (h : Env r s) (x : Ix K) :
    number s x = x.eval r := (run_spec r s h x).1.1

theorem Env.price (h : Env r s) (x : Ix K) :
    price s x ≤ x.cost r := (run_spec r s h x).2

theorem Env.test (h : Env r s) (x y : Ix K) :
    ((subtract (operand s x).value (operand s y).value).2 = true ↔ x.eval r < y.eval r) ∧
    (operand s x).steps+(operand s y).steps+
      columns (operand s x).value (operand s y).value+1 ≤
      32*(2*(x.cost r+y.cost r)+1) := by
  have a := run_spec r s h x
  have b := run_spec r s h y
  constructor
  · rw [(subtract_spec _ _).2]
    exact (by rw [operand,operand,a.1.1,b.1.1])
  have p := a.1.short.trans (x.output r)
  have q := b.1.short.trans (y.output r)
  have := a.2
  have := b.2
  unfold columns operand
  omega

theorem batch_refines {u v : ℕ → Built} (h : ∀ i, Refines (u i) (v i)) (n i : ℕ) :
    Refines (batch u n i) (batch v n i) := by
  induction n generalizing i with
  | zero => exact Refines.refl _
  | succ n ih =>
    rw [batch,batch]
    exact (h i).cat (ih _) _ (by omega)

theorem descend_refines {a a' : ℕ → Built} {b b' : ℕ → ℕ → (ℕ → Built) → Built}
    (v : ∀ k, Refines (a k) (a' k))
    (h : ∀ i j u w, (∀ k, Refines (u k) (w k)) → Refines (b i j u) (b' i j w))
    (n k : ℕ) : Refines (descend a b n k) (descend a' b' n k) := by
  induction n generalizing k with
  | zero => exact (v k).extra (by decide)
  | succ n ih =>
    rw [descend,descend]
    exact (h n k _ _ ih).extra (by omega)

end SU8.IndexBits
