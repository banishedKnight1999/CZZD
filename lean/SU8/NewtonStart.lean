import SU8.IntervalSearch
import SU8.NewtonPrecision

/-! Find an initial point by binary search on the distance exponent,
then a fixed number of bisections depending only on the degree. -/
open Polynomial Set
namespace SU8.Newton
set_option maxHeartbeats 1100000

def span (f : ℕ → Bool) (w : ℕ) := index (search (f ∘ index) (rounds (w+1)) 0 (w+1)).2
def locate (f : ℕ → Bool) (w k : ℕ) := (search f k 0 (span f w)).2

noncomputable section

theorem span_bound {f : ℕ → Bool} {D : ℝ} {w : ℕ} (e : ∀ i, f i = true ↔ (i:ℝ) < D)
    (hd : 0 < D) (hw : D ≤ 2^w) :
    D ≤ span f w ∧ ((span f w:ℝ) ≤ 1 ∨ (span f w:ℝ) ≤ 2*D) := by
  let u := search (f ∘ index) (rounds (w+1)) 0 (w+1)
  have h : (index u.1:ℝ) ≤ D ∧ D ≤ (index u.2:ℝ) :=
    bracket (f:=f ∘ index) (F:=fun i => (index i:ℝ)) (fun i => e _) _ _ _
      (by simpa [index] using hd.le) (by simpa [index] using hw)
  refine ⟨h.2,?_⟩
  rcases exponents (f ∘ index) w with a|a
  · left;exact_mod_cast (show index u.2 ≤ 1 from a)
  · have k : (index u.2:ℝ) ≤ 2*index u.1 := by exact_mod_cast (show index u.2 ≤ 2*index u.1 from a)
    exact Or.inr (k.trans (by linarith [h.1]))

theorem locate_bound {f : ℕ → Bool} {D : ℝ} {w k : ℕ} (e : ∀ i, f i = true ↔ (i:ℝ) < D)
    (hd : 0 < D) (hw : D ≤ 2^w) :
    D ≤ locate f w k ∧ (locate f w k:ℝ)-D ≤ 1 ∨
    D ≤ locate f w k ∧ 2^k*((locate f w k:ℝ)-D-1) ≤ 2*D := by
  obtain ⟨hs,hu⟩ := span_bound e hd hw
  let u := search f k 0 (span f w)
  have hb : (u.1:ℝ) ≤ D ∧ D ≤ (u.2:ℝ) :=
    bracket (F:=fun i => (i:ℝ)) e _ _ _ (by simpa using hd.le) hs
  have ht := width f k 0 (span f w) (Nat.zero_le _)
  rcases hu with a|a
  · have h : (u.2:ℝ) ≤ span f w := by exact_mod_cast (show u.2 ≤ span f w from ht.2.2.1)
    left
    exact ⟨hb.2,show (u.2:ℝ)-D ≤ 1 by linarith⟩
  · right
    refine ⟨hb.2,?_⟩
    have m : 2^k*(u.2-u.1) ≤ span f w + 2^k := by
      have c : 2^k*(u.2-u.1)+1 ≤ span f w-0+2^k := ht.2.2.2
      omega
    have r : (2:ℝ)^k*((u.2:ℝ)-u.1) ≤ (span f w:ℝ) + 2^k := by
      rw [← Nat.cast_sub (show u.1 ≤ u.2 from ht.2.1)]
      exact_mod_cast m
    change 2^k*((u.2:ℝ)-D-1) ≤ 2*D
    have v := mul_le_mul_of_nonneg_left hb.1 (by positivity : (0:ℝ) ≤ 2^k)
    linarith

def below (p : ℤ[X]) (a b : ℤ) (i : ℕ) := decide (a+i ≤ b ∧ eval (a+i) p < 0)

def startup (n : ℕ) := rounds (16*rate n)
def start (p : ℤ[X]) (a b : ℤ) (w k : ℕ) := min b (a+locate (below p a b) w k)

variable {n w : ℕ} {p : ℤ[X]} {a b : ℤ} {r : ℝ}

theorem test (h : Piece (liftZ p) a b r) (i : ℕ) :
    below p a b i = true ↔ (i:ℝ) < r-a := by
  rw [below,decide_eq_true_eq,lt_sub_iff_add_lt',← Int.cast_natCast (R:=ℝ),← Int.cast_add]
  have he : (a:ℝ) ≤ ((a+(i:ℤ):ℤ):ℝ) := by exact_mod_cast (by omega : a ≤ a+(i:ℤ))
  have hr : r ∈ Icc (a:ℝ) b := ⟨h.left.le,h.right⟩
  constructor
  · rintro ⟨le,lt⟩
    have hx : ((a+(i:ℤ):ℤ):ℝ) ∈ Icc (a:ℝ) b := ⟨he,by exact_mod_cast le⟩
    apply (h.strict.lt_iff_lt hx hr).mp
    rw [at_int,h.zero]
    exact_mod_cast lt
  · intro lt
    have hx : ((a+(i:ℤ):ℤ):ℝ) ∈ Icc (a:ℝ) b := ⟨he,lt.le.trans h.right⟩
    have e := h.strict hx hr lt
    dsimp only at e
    rw [at_int,h.zero] at e
    exact ⟨by exact_mod_cast hx.2,by exact_mod_cast e⟩

end
end SU8.Newton
