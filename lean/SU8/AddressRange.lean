import SU8.SizedRows

/-! A local bound on the row count and length also bounds every clamped index used
by the next instruction. -/
open SU8.Net SU8.Board
namespace SU8.Wiring
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

variable {P : Type} {u : P → Bool} {k n m j : ℕ}
variable {t b d : Buffer P} {p q r : Pin P} {v : Bool} {x y : ℕ}
variable {a f : Line P}
variable {s b' : Archive P}

theorem Fits.pad (h : Fits n s) (u : n ≤ k) : Fits k s :=
  ⟨h.1.trans u,fun i => (h.2 i).trans u⟩

theorem size_extend (s b : Archive P) (n : ℕ) :
    (extend s n b).size = b.size+n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [extend,ih,Array.size_push];omega

theorem Fits.combine (h : Fits k s) (d : Fits m b') (j : ℕ) :
    Fits (k+m+max 1 j) (extend s j b') := by
  constructor
  · rw [size_extend];have := d.1;omega
  intro i
  rw [peek_extend]
  split
  · exact (h.2 _).trans (by omega)
  exact (d.2 _).trans (by omega)

theorem fee_pos (o : UnitOp) : 1 ≤ o.fee := by cases o <;> simp [UnitOp.fee] <;> omega

def within (k : ℕ) : UnitOp → Prop
  | .copy i d n => i ≤ k ∧ d ≤ k ∧ n ≤ k
  | .lit n x => n ≤ k ∧ x < 2^n
  | .up n d => n+d ≤ k
  | .plus n | .minus n | .cmp n | .choose n => n ≤ k
  | .lut _ => True

theorem restricted (h : Fits k s) (o : UnitOp) (v : o.fee ≤ k) :
    within k (restrict s o) := by
  cases o with
  | copy i d n =>
    rw [restrict,within]
    exact ⟨(min_le_right _ _).trans h.1,(min_le_right _ _).trans (h.2 _),
      (Nat.le_succ _).trans v⟩
  | lit n x =>
    rw [restrict,within]
    exact ⟨(Nat.le_succ _).trans v,Nat.mod_lt _ (by positivity)⟩
  | lut _ => trivial
  | _ => simp only [restrict,within,UnitOp.fee] at *;omega

theorem result_size (a : Sheet) (t : Buffer P) (s : Archive P) :
    Fits a.fee (route a t s).2 := by
  induction a generalizing t s with
  | empty => exact Fits.blank _
  | unit o => exact Fits.one (fee_pos o) (single_size _ _ _)
  | cat n a b l r => exact (l t s).combine (r (route a t s).1 s) _
  | pipe a b l r =>
    rw [route]
    exact (r _ _).pad (by rw [Sheet.fee];omega)

end SU8.Wiring
