import SU8.RowArchive

/-! Single-pass lowering into a finite gate list. Reusing a scratch input leaves all
previous pins valid. -/
open SU8.Net SU8.Board
namespace SU8.Wiring
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

variable {P : Type} {u : P → Bool} {k n m j : ℕ}
variable {t b d : Buffer P} {p q r : Pin P} {v : Bool} {x y : ℕ}
variable {a f : Line P}
variable {w : Bus} {s : Archive P}

def route : Sheet → Buffer P → Archive P → Buffer P × Archive P
  | .empty, t, _ => (t,#[])
  | .unit op, t, s =>
    let a := single t (peek s) op
    (a.1,#[].push a.2)
  | .cat n a b, t, s =>
    let l := route a t s
    let r := route b l.1 s
    (r.1,extend l.2 n r.2)
  | .pipe a b, t, s =>
    let l := route a t s
    route b l.1 l.2

theorem route_eval (h : Stores u t s w) (a : Sheet) :
    Goes u t (route a t s).1 a.fee ∧
    Stores u (route a t s).1 (route a t s).2 (a.run w) := by
  induction a generalizing w t s with
  | empty => exact ⟨.skip _,empty_eval _⟩
  | unit op =>
    obtain ⟨e,v⟩ := execute_unit h op
    exact ⟨e,pack_eval v⟩
  | cat n a b la lb =>
    obtain ⟨e,v⟩ := la h
    obtain ⟨g,z⟩ := lb (h.mono e)
    rw [route,Sheet.fee,Sheet.run]
    exact ⟨(e.seq g).pad (Nat.le_add_right _ _),merge_eval (v.mono g) z n⟩
  | pipe a b la lb =>
    obtain ⟨e,v⟩ := la h
    obtain ⟨g,z⟩ := lb v
    rw [route,Sheet.fee,Sheet.run]
    exact ⟨(e.seq g).pad (Nat.le_add_right _ _),z⟩

def emit (s : Archive P) (a : Sheet) := route a (start P) s

theorem emit_eval (h : Stores u (start P) s w) (a : Sheet) :
    (emit s a).1.len ≤ a.fee ∧ safe (emit s a).1.cells ∧
      Stores u (emit s a).1 (emit s a).2 (a.run w) := by
  obtain ⟨e,v⟩ := route_eval h a
  refine ⟨?_,e.safe trivial,v⟩
  simpa only [start,zero_add,emit] using e.fits

end SU8.Wiring
