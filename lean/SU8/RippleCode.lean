import SU8.PinRows

/-! A two-output full adder. The high bit controls the next digit, including the
final overflow pin. -/
open SU8.Net SU8.Board
namespace SU8.Wiring
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

variable {P : Type} {u : P → Bool} {k n m j : ℕ}
variable {t b d : Buffer P} {p q r : Pin P} {v : Bool} {x y : ℕ}
variable {a f : Line P}
open SU8.BitNetwork (low high low_bit high_bits)

def tailFrom (a : Line P) (j : ℕ) : ℕ → Pin P := fun i => a (i+j)

theorem drop_eval (h : Bits u t (tailFrom a j) x) : Bits u t (tailFrom a (j+1)) (x/2) := by
  intro i
  rw [← Nat.testBit_succ]
  simpa [tailFrom,add_assoc,add_left_comm,add_comm] using h (i+1)

def ripple (a f : Line P) : ℕ → ℕ → Buffer P → Pin P → Buffer P × List (Pin P)
  | 0, _, t, c => (t,[c])
  | n+1, j, t, c =>
    let s := triple t (a j) (f j) c low
    let d := triple s.1 (a j) (f j) c high
    let r := ripple a f n (j+1) d.1 d.2
    (r.1,s.2::r.2)

theorem single_eval (h : At u t p v) : Bits u t (cached [p]) v.toNat := by
  exact flag_eval h

theorem half_lt (h : x < 2^(n+1)) : x/2 < 2^n :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by rwa [← pow_succ])

theorem ripple_eval (ha : Bits u t (tailFrom a j) x) (hf : Bits u t (tailFrom f j) y)
    (hc : At u t p v) (hx : x < 2^n) (hy : y < 2^n) :
    Goes u t (ripple a f n j t p).1 (10*n) ∧
      Bits u (ripple a f n j t p).1 (cached (ripple a f n j t p).2) (x+y+v.toNat) := by
  induction n generalizing j t p x y v with
  | zero =>
    have h : x+y+v.toNat = v.toNat := by simp at hx hy;simp [hx,hy]
    rw [ripple,h,Nat.mul_zero]
    exact ⟨.skip _,single_eval hc⟩
  | succ n ih =>
    have a₀ : At u t (a j) (x.testBit 0) := by simpa [tailFrom] using ha 0
    have f₀ : At u t (f j) (y.testBit 0) := by simpa [tailFrom] using hf 0
    obtain ⟨e,h⟩ := triple_eval a₀ f₀ hc low
    obtain ⟨g,z⟩ := triple_eval (a₀.mono e) (f₀.mono e) (hc.mono e) high
    have l := e.seq g
    obtain ⟨w,k⟩ := ih ((drop_eval ha).mono l) ((drop_eval hf).mono l) z
      (half_lt hx) (half_lt hy)
    rw [ripple]
    refine ⟨(l.seq w).pad (by omega),?_⟩
    intro i
    cases i with
    | zero =>
      rw [cached_get,low_bit]
      exact h.mono (g.seq w)
    | succ i =>
      rw [cached_get,Nat.testBit_succ,high_bits]
      have q := k i
      rw [cached_get] at q
      exact q

def addRows (n : ℕ) (t : Buffer P) (a f : Line P) (c : Pin P) : Buffer P × Line P :=
  let z := ripple a f n 0 t c
  (z.1,cached z.2)

theorem addRows_eval (ha : Bits u t a x) (hf : Bits u t f y) (hc : At u t p v)
    (hx : x < 2^n) (hy : y < 2^n) :
    Goes u t (addRows n t a f p).1 (10*n) ∧
      Bits u (addRows n t a f p).1 (addRows n t a f p).2 (x+y+v.toNat) :=
  ripple_eval (j:=0) (a:=a) (f:=f) ha hf hc hx hy

end SU8.Wiring
