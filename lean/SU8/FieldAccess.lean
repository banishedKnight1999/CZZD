import SU8.WireFormat

/-! A fixed array gives direct access to the numbered fields of the word. Its order
is checked against the gate layout. -/
open SU8.Encoding
namespace SU8.WireFormat
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {p : ℕ}
def order : Array Slot :=
  #[.full 0 0,.full 0 1,.full 0 2,.angle 1,.angle 0,
    .two 0 0,.two 0 1,.two 1 0,.two 1 1,.two 2 0,.two 2 1,.two 3 0,.two 3 1,
    .two 4 0,.two 4 1,.two 5 0,.two 5 1,.two 6 0,.two 6 1,.two 7 0,.two 7 1,
    .full 2 0,.full 2 1,.full 2 2,.three 0 0,.three 0 1,.three 1 0,.three 1 1,
    .three 2 0,.three 2 1,.three 3 0,.three 3 1,.three 4 0,.three 4 1,
    .full 1 0,.full 1 1,.full 1 2,.angle 2,.angle 3,.full 3 0,.full 3 1,.full 3 2,
    .zz12 0,.zz13 0,.zz23 0,.zz12 1,.zz13 1,.zz23 1,.zz12 2,.zz23 2,
    .zz12 3,.zz13 2,.zz23 3,.zz12 4,.zz13 3,.zz23 4,
    .zz13 4,.zz23 5,.zz13 5,.zz23 6,
    .zz12 5,.zz13 6,.zz23 7]

def atSlot (i : Fin 63) : Slot := order[i.val]'(show i.val < 63 from i.isLt)

theorem atSlot_eq (i : Fin 63) : atSlot i = slot i := by
  fin_cases i <;> rfl

def packedFields (v : Packets p) := get v ∘ atSlot

theorem packedFields_eq (v : Packets p) : packedFields v = fields v := by
  funext i
  simp only [packedFields,fields,Function.comp_apply,atSlot_eq]

end SU8.WireFormat
