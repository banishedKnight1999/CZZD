import SU8.AddressRange

/-! Charged routing uses bounded indices and returns exactly the original gate tape
and pin archive. -/
open SU8.Net SU8.Board
namespace SU8.Wiring
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

variable {P : Type} {u : P → Bool} {k n m j : ℕ}
variable {t b d : Buffer P} {p q r : Pin P} {v : Bool} {x y : ℕ}
variable {a f : Line P}
variable {s : Archive P} {w : Bus}

/-- A routing step is a row access, a pin transfer or an emission of
a constant-size gate record. The ripple carries and all selector
outputs are materialized. -/
def visits : UnitOp → ℕ
  | .copy _ _ n | .lit n _ => 4*n+8
  | .up n d => 4*(n+d)+8
  | .plus n => 64*n+16
  | .minus n | .cmp n => 96*n+32
  | .choose n => 24*n+12
  | .lut _ => 8

theorem visits_bound (o : UnitOp) : visits o ≤ 8*o.fee := by
  cases o <;> simp only [visits,UnitOp.fee] <;> omega

structure Drawing (P : Type) where
  buffer : Buffer P
  rows : Archive P
  steps : ℕ

def draw : Sheet → Buffer P → Archive P → Drawing P
  | .empty,t,_ => ⟨t,#[],1⟩
  | .unit o,t,s =>
    let a := restrict s o
    let y := single t (peek s) a
    ⟨y.1,#[].push y.2,visits a+1⟩
  | .cat n a b,t,s =>
    let l := draw a t s
    let r := draw b l.buffer s
    ⟨r.buffer,extend l.rows n r.rows,l.steps+r.steps+4*n+1⟩
  | .pipe a b,t,s =>
    let l := draw a t s
    let r := draw b l.buffer l.rows
    ⟨r.buffer,r.rows,l.steps+r.steps+1⟩

theorem draw_eval (a : Sheet) (t : Buffer P) (s : Archive P) :
    (draw a t s).buffer = (route a t s).1 ∧ (draw a t s).rows = (route a t s).2 := by
  induction a generalizing t s with
  | empty => exact ⟨rfl,rfl⟩
  | unit o => simp only [draw,route,bounded_single,and_self]
  | cat n a b l r =>
    simp only [draw,route,(l _ _).1,(l _ _).2,(r _ _).1,(r _ _).2,and_self]
  | pipe a b l r =>
    simp only [draw,route,(l _ _).1,(l _ _).2,(r _ _).1,(r _ _).2,and_self]

theorem draw_steps (a : Sheet) (t : Buffer P) (s : Archive P) :
    (draw a t s).steps ≤ 10*a.fee+1 := by
  induction a generalizing t s with
  | empty => exact le_rfl
  | unit o =>
    have h := visits_bound (restrict s o)
    rw [restrict_fee] at h
    simp only [draw,Sheet.fee]
    omega
  | cat n a b l r =>
    have d := l t s
    have e := r (draw a t s).buffer s
    simp only [draw,Sheet.fee]
    omega
  | pipe a b l r =>
    have d := l t s
    have e := r (draw a t s).buffer (draw a t s).rows
    simp only [draw,Sheet.fee]
    omega

end SU8.Wiring
