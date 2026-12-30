import SU8.RippleCode

/-! Independent bit operations on fixed-width words. Each digit can read the original pins. -/
open SU8.Net SU8.Board
namespace SU8.Wiring
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

variable {P : Type} {u : P → Bool} {k n m j : ℕ}
variable {t b d : Buffer P} {p q r : Pin P} {v : Bool} {x y : ℕ}
variable {a f : Line P}
abbrev Writer (P : Type) := Buffer P → ℕ → Buffer P × Pin P

def strip (g : Writer P) : ℕ → ℕ → Buffer P → Buffer P × List (Pin P)
  | 0, _, t => (t,[])
  | n+1, j, t =>
    let s := g t j
    let r := strip g n (j+1) s.1
    (r.1,s.2::r.2)

theorem strip_eval (g : Writer P) (z : ℕ → Bool)
    (e : ∀ b m, Goes u t b m → ∀ i, j ≤ i → i < j+n →
      Goes u b (g b i).1 k ∧ At u (g b i).1 (g b i).2 (z i)) :
    Goes u t (strip g n j t).1 (k*n) ∧ ∀ i,
      At u (strip g n j t).1 (cached (strip g n j t).2 i) (if i < n then z (i+j) else false) := by
  induction n generalizing t j with
  | zero =>
    rw [strip,Nat.mul_zero]
    refine ⟨.skip _,?_⟩
    intro i
    simp only [cached_get,List.getElem?_nil,Option.getD,if_neg (Nat.not_lt_zero i)]
    exact literal _ _
  | succ n ih =>
    obtain ⟨a,h⟩ := e t _ (.skip _) j le_rfl (by omega)
    obtain ⟨c,w⟩ := ih (j:=j+1) (t:=(g t j).1)
      (fun b m p i hi li => e b _ (a.seq p) i (by omega) (by omega))
    rw [strip]
    refine ⟨(a.seq c).pad (by rw [Nat.mul_succ];omega),?_⟩
    intro i
    cases i with
    | zero =>
      rw [cached_get,if_pos (by omega),zero_add]
      exact h.mono c
    | succ i =>
      rw [cached_get,show i+1+j = i+(j+1) by omega]
      have d := w i
      rw [cached_get] at d
      simpa only [Nat.succ_lt_succ_iff,List.getElem?_cons_succ] using d

def digits (n : ℕ) (t : Buffer P) (g : Writer P) : Buffer P × Line P :=
  let s := strip g n 0 t
  (s.1,cached s.2)

theorem digits_eval (g : Writer P) (hx : x < 2^n)
    (e : ∀ b m, Goes u t b m → ∀ i, i < n →
      Goes u b (g b i).1 k ∧ At u (g b i).1 (g b i).2 (x.testBit i)) :
    Goes u t (digits n t g).1 (k*n) ∧ Bits u (digits n t g).1 (digits n t g).2 x := by
  obtain ⟨b,v⟩ := strip_eval (u:=u) (t:=t) (n:=n) (j:=0) (k:=k) g x.testBit
    (fun b m l i _ hi => e b m l i (by omega))
  refine ⟨b,?_⟩
  intro i
  by_cases h : i < n
  · simpa only [if_pos h,add_zero] using v i
  have p : x.testBit i = false := by
    conv => lhs;rw [← Nat.mod_eq_of_lt hx,Nat.testBit_mod_two_pow]
    simp [h]
  rw [p]
  simpa only [if_neg h] using v i

def invert (n : ℕ) (t : Buffer P) (a : Line P) :=
  digits n t (fun b i => gate b (a i) (.lit false) (fun x _ => !x))

theorem invert_eval (h : Bits u t a x) (hx : x < 2^n) :
    Goes u t (invert n t a).1 n ∧ Bits u (invert n t a).1 (invert n t a).2 (2^n-(x+1)) := by
  conv => lhs;arg 4;rw [← one_mul n]
  apply digits_eval _ (by omega)
  intro b m e i hi
  simpa [Nat.testBit_two_pow_sub_succ hx,hi] using
    (gate_eval ((h i).mono e) (literal b false) (fun x _ => !x))

def selectLine (n : ℕ) (t : Buffer P) (p : Pin P) (a f : Line P) :=
  digits n t (fun b i => switch b p (a i) (f i))

theorem selectLine_eval (hc : At u t p v) (ha : Bits u t a x) (hf : Bits u t f y)
    (hx : x < 2^n) (hy : y < 2^n) :
    Goes u t (selectLine n t p a f).1 (3*n) ∧
      Bits u (selectLine n t p a f).1 (selectLine n t p a f).2 (if v then x else y) := by
  apply digits_eval _ (by split <;> assumption)
  intro b m e i _
  have h := switch_eval (hc.mono e) ((ha i).mono e) ((hf i).mono e)
  cases v <;> exact h

end SU8.Wiring
