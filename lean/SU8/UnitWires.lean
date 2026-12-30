import SU8.DifferenceCode

/-! All eight straight-line word operations compile to two-input gates and array lookups. -/
open SU8.Net SU8.Board
namespace SU8.Wiring
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

variable {P : Type} {u : P → Bool} {k n m j : ℕ}
variable {t b d : Buffer P} {p q r : Pin P} {v : Bool} {x y : ℕ}
variable {a f : Line P}
def moved (a : Line P) (n k : ℕ) : Line P :=
  tab (n+k) (fun i => if k ≤ i then a (i-k) else .lit false)

theorem moved_eval (ha : Bits u t a x) (n k : ℕ) :
    Bits u t (moved a n k) (2^k * cut n x) := by
  intro i
  rw [moved,get_tab,Nat.testBit_two_pow_mul,cut,Nat.testBit_mod_two_pow]
  by_cases h : k ≤ i
  · by_cases l : i < n+k
    · simpa [l,h,show i-k<n by omega] using ha (i-k)
    · simpa [l,h,show ¬ i-k<n by omega] using (literal (u:=u) t false)
  simpa [h,show i<n+k by omega] using (literal (u:=u) t false)

def slice (a : Line P) (n k : ℕ) := tab n (tailFrom a k)

theorem slice_eval (h : Bits u t a x) (n k : ℕ) :
    Bits u t (slice a n k) (cut n (x/2^k)) := by
  apply tab_eval
  intro i _
  rw [Nat.testBit_div_two_pow]
  exact h (i+k)

def fixed (P : Type) (n x : ℕ) : Line P := tab n (fun i => .lit (x.testBit i))

theorem fixed_eval (t : Buffer P) (n x : ℕ) :
    Bits u t (fixed P n x) (cut n x) :=
  tab_eval (fun _ _ => literal _ _)

abbrev Rows (P : Type) := ℕ → Line P

def Carries (u : P → Bool) (t : Buffer P) (z : Rows P) (w : Bus) :=
  ∀ i, Bits u t (z i) (w i)

variable {z : Rows P} {w : Bus}

theorem Carries.mono (h : Carries u t z w) (e : Goes u t b k) : Carries u b z w :=
  fun i => (h i).mono e

def single (t : Buffer P) (z : Rows P) : UnitOp → Buffer P × Line P
  | .copy i d n => (t,slice (z i) n d)
  | .lit n x => (t,fixed P n x)
  | .up n k => (t,moved (z 0) n k)
  | .plus n => plusLine n t (z 0) (z 1)
  | .minus n => minusLine n t (z 0) (z 1)
  | .cmp n => cmpLine n t (z 0) (z 1)
  | .choose n => selectLine n t (z 0 0) (tab n (z 1)) (tab n (z 2))
  | .lut r =>
    let v := gate t (z 0 0) (z 1 0) r.apply
    (v.1,flag v.2)

theorem execute_unit (h : Carries u t z w) (op : UnitOp) :
    Goes u t (single t z op).1 op.fee ∧
      Bits u (single t z op).1 (single t z op).2 (op.eval w) := by
  cases op <;> rw [single,UnitOp.fee,UnitOp.eval]
  · exact ⟨(Goes.skip _).pad (Nat.zero_le _),slice_eval (h _) _ _⟩
  · exact ⟨(Goes.skip _).pad (Nat.zero_le _),fixed_eval _ _ _⟩
  · exact ⟨(Goes.skip _).pad (Nat.zero_le _),moved_eval (h _) _ _⟩
  · rename_i n
    obtain ⟨e,v⟩ := plusLine_eval (h 0) (h 1) n
    exact ⟨e.pad (by omega),v⟩
  · rename_i n
    obtain ⟨e,v⟩ := minusLine_eval (h 0) (h 1) n
    exact ⟨e.pad (by omega),v⟩
  · rename_i n
    obtain ⟨e,v⟩ := cmpLine_eval (h 0) (h 1) n
    exact ⟨e.pad (by omega),v⟩
  · rename_i n
    obtain ⟨e,v⟩ := selectLine_eval (h 0 0) ((h 1).cut n) ((h 2).cut n)
      (cut_bound _ _) (cut_bound _ _)
    exact ⟨e.pad (by omega),v⟩
  · rename_i r
    obtain ⟨e,v⟩ := gate_eval (h 0 0) (h 1 0) r.apply
    exact ⟨e.pad (by decide),flag_eval v⟩

end SU8.Wiring
