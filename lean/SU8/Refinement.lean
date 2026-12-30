import SU8.RationalDecision

/-! Doubling loop of Appendix C.3. A stream of rational approximants is
the only information about an individual root used by the decision code. -/
open SU8.RootFamily SU8.BitCost SU8.Doubling SU8.RationalDecision Polynomial
namespace SU8.Refinement
set_option maxHeartbeats 800000

def Calibrated (n k C : ℕ) := 1 ≤ C ∧ ∀ (p f : ℤ[X]) (v : ℕ) (z : ℝ),
    p.natDegree = n → p ≠ 0 → value p z = 0 → f.natDegree < k →
    1 ≤ v → small p v → small f v →
    |z| ≤ 2^(C*v)+1 ∧ ∃ l : List ℤ, presents (C*v) l (value f z)

theorem calibrate (n k : ℕ) : ∃ C, Calibrated n k C := simultaneous n k

def Accurate (u : ℕ → ℚ) (z : ℝ) := ∀ κ : ℕ, |(u κ:ℝ)-z| ≤ 1/2^κ

def trial (k C v : ℕ) (f : ℤ[X]) (u : ℕ → ℚ) (i : ℕ) :=
  probe f (u (2^i)) k v (C*v) (2^i)

def first (t : ℕ → Option ℤ) : List ℕ → Option ℤ
  | [] => none
  | i :: l => match t i with
    | some s => some s
    | none => first t l

theorem visit (t : ℕ → Option ℤ) (l : List ℕ) (h : ∃ i ∈ l, ∃ s, t i = some s) :
    ∃ s, first t l = some s ∧ ∃ i ∈ l, t i = some s := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rw [first]
    cases hi : t i with
    | some s => exact ⟨s,rfl,i,by simp,hi⟩
    | none =>
      obtain ⟨j,hj,s,hs⟩ := h
      have h' : j ∈ l := (List.mem_cons.mp hj).resolve_left (by rintro rfl;rw [hi] at hs;contradiction)
      obtain ⟨r,e,j,hj,w⟩ := ih ⟨j,h',s,hs⟩
      exact ⟨r,e,j,List.mem_cons_of_mem _ hj,w⟩

def result (k C v : ℕ) (f : ℤ[X]) (u : ℕ → ℚ) :=
  first (trial k C v f u) (rounds (target k C*v))

def bill (A e n G k C v : ℕ) (f : ℤ[X]) (u : ℕ → ℚ) :=
  scanBill (fun i => (trial k C v f u i).isSome)
    (price A e n G v) (rounds (target k C*v))

variable {n k C v : ℕ} {p f : ℤ[X]} {u : ℕ → ℚ} {z : ℝ}

theorem cost (A e n G k C : ℕ) (hv : 1 ≤ v) (f : ℤ[X]) (u : ℕ → ℚ) :
    bill A e n G k C v f u ≤ fast (constant A e n G (target k C)) (e+1) v :=
  Doubling.cost A e n G (by unfold target;omega) hv _

theorem correct (h : Calibrated n k C) (hn : p.natDegree = n) (hp : p ≠ 0)
    (hz : value p z = 0) (hk : f.natDegree < k)
    (hv : 1 ≤ v) (h₁ : small p v) (h₂ : small f v) (ha : Accurate u z) :
    ∃ s, result k C v f u = some s ∧ signOf (value f z) s ∧
      ∃ i, 2^i ≤ 2*(target k C*v) ∧ trial k C v f u i = some s := by
  obtain ⟨size,l,gap⟩ := h.2 p f v z hn hp hz hk hv h₁ h₂
  obtain ⟨i,hi,wi⟩ := last (target k C*v)
  obtain ⟨s,hs,j,hj,t⟩ := visit (trial k C v f u) _ ⟨i,hi,terminal hv wi.le f _⟩
  exact ⟨s,hs,sound hk h₂ size gap (ha _) t,j,Doubling.width
    (Nat.mul_pos (by unfold target;omega) hv) hj,t⟩

end SU8.Refinement
