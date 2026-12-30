import SU8.Reply

/-! The finite input alphabet of the register compiler. Every
non-size address selects one natural component of a rational entry. -/
namespace SU8.Net
open SU8.Reply

inductive InputKey
  | length
  | prec
  | entry (j k : Fin 8) (imaginary : Bool) (part : Fin 3)

def component (q : ℚ) (k : Fin 3) : ℕ :=
  if k = 0 then q.num.toNat else if k = 1 then (-q.num).toNat else q.den

def source (L p : ℕ) (R : Input) : InputKey → ℕ
  | .length => L
  | .prec => p
  | .entry j k b s => component (if b then (R j k).2 else (R j k).1) s

end SU8.Net
