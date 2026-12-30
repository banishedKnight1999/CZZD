import SU8.MeasuredRouting

/-! All live input and output rows, clock values and copy offsets stay in range,
even inside nested forks. -/
open SU8.Net SU8.Board
namespace SU8.Wiring
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

variable {P : Type} {u : P → Bool} {k n m j : ℕ}
variable {t b d : Buffer P} {p q r : Pin P} {v : Bool} {x y : ℕ}
variable {a f : Line P}
variable {s : Archive P} {w : Bus}

def FitsAt (k : ℕ) (t : Buffer P) (s : Archive P) := t.len ≤ k ∧ Fits k s

def Entries (k : ℕ) : Sheet → Buffer P → Archive P → Prop
  | .empty,t,s => FitsAt k t s
  | .unit o,t,s => FitsAt k t s ∧ within k (restrict s o)
  | .cat n a b,t,s => n ≤ k ∧ Entries k a t s ∧ Entries k b (draw a t s).buffer s
  | .pipe a b,t,s => Entries k a t s ∧ Entries k b (draw a t s).buffer (draw a t s).rows

theorem entries_fit (a : Sheet) (h : Stores u t s w)
    (v : t.len+a.fee ≤ k) (d : Fits k s) :
    Entries k a t s ∧ FitsAt k (draw a t s).buffer (draw a t s).rows := by
  constructor
  · induction a generalizing t s w with
    | empty => exact ⟨(Nat.le_add_right _ _).trans v,d⟩
    | unit o => exact ⟨⟨(Nat.le_add_right _ _).trans v,d⟩,restricted d o
        ((Nat.le_add_left _ _).trans v)⟩
    | cat n a b l r =>
      obtain ⟨e,_⟩ := route_eval h a
      have := e.fits
      rw [Sheet.fee] at v
      rw [Entries,(draw_eval _ _ _).1]
      exact ⟨by omega,l h (by omega) d,r (h.mono e) (by omega) d⟩
    | pipe a b l r =>
      obtain ⟨e,g⟩ := route_eval h a
      have := e.fits
      rw [Sheet.fee] at v
      rw [Entries,(draw_eval _ _ _).1,(draw_eval _ _ _).2]
      exact ⟨l h (by omega) d,r g (by omega) ((result_size a t s).pad (by omega))⟩
  rw [(draw_eval _ _ _).1,(draw_eval _ _ _).2]
  exact ⟨(route_eval h a).1.fits.trans v,(result_size _ _ _).pad (by omega)⟩

end SU8.Wiring
