import SU8.TapeGrowth

/-! A word is backed by a finite array. Its out-of-range pins are fixed at zero. -/
open SU8.Net SU8.Board
namespace SU8.Wiring
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

variable {P : Type} {u : P → Bool} {k n m j : ℕ}
variable {t b d : Buffer P} {p q r : Pin P} {v : Bool} {x y : ℕ}
structure Line (P : Type) where
  cells : Array (Pin P)

def Line.atBit (a : Line P) (i : ℕ) : Pin P := a.cells[i]?.getD (.lit false)

instance : CoeFun (Line P) (fun _ => ℕ → Pin P) := ⟨Line.atBit⟩

def Bits (u : P → Bool) (t : Buffer P) (a : ℕ → Pin P) (x : ℕ) :=
  ∀ i, At u t (a i) (x.testBit i)

def blank (P : Type) : Line P := ⟨#[]⟩

def tab (n : ℕ) (a : ℕ → Pin P) : Line P :=
  ⟨Array.ofFn (fun i : Fin n => a i)⟩

def cached (s : List (Pin P)) : Line P := ⟨s.toArray⟩

theorem get_tab (a : ℕ → Pin P) (n i : ℕ) :
    tab n a i = if i < n then a i else .lit false := by
  by_cases h : i < n
  · simp [Line.atBit,tab,h,Array.getElem?_eq_getElem]
  simp [Line.atBit,tab,h,Array.getElem?_eq_none (by simpa using (not_lt.mp h) :
    (Array.ofFn (fun i : Fin n => a i)).size ≤ i)]

theorem cached_get (s : List (Pin P)) (i : ℕ) :
    cached s i = s[i]?.getD (.lit false) := by simp [Line.atBit,cached]

theorem blank_eval (t : Buffer P) : Bits u t (blank P) 0 := by
  intro i
  simp only [Line.atBit,blank,Array.getElem?_empty,Option.getD,Nat.zero_testBit]
  exact literal _ _

variable {a f : ℕ → Pin P}

theorem Bits.mono (h : Bits u t a x) (e : Goes u t b k) : Bits u b a x :=
  fun i => (h i).mono e

theorem cut_bound (n x : ℕ) : cut n x < 2^n := Nat.mod_lt _ (by positivity)

theorem tab_eval (h : ∀ i, i < n → At u t (a i) (x.testBit i)) :
    Bits u t (tab n a) (cut n x) := by
  intro i
  by_cases hi : i < n
  · simpa [get_tab,cut,Nat.testBit_mod_two_pow,hi] using h i hi
  simp only [get_tab,if_neg hi,cut,Nat.testBit_mod_two_pow]
  simpa [hi] using (literal (u:=u) t false)

theorem Bits.cut (h : Bits u t a x) (n : ℕ) : Bits u t (tab n a) (Board.cut n x) :=
  tab_eval (fun i _ => h i)

def flag (p : Pin P) : Line P := cached [p]

theorem flag_eval (h : At u t p v) : Bits u t (flag p) v.toNat := by
  intro i
  cases i with
  | zero => cases v <;> exact h
  | succ i =>
    have z : v.toNat/2 = 0 := by cases v <;> rfl
    simp only [flag,cached_get,List.getElem?_cons_succ,List.getElem?_nil,Option.getD,
      Nat.testBit_succ,z,Nat.zero_testBit]
    exact literal _ _

end SU8.Wiring
