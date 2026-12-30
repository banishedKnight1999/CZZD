import SU8.FieldLayout

/-! Convert both ways between the gate groups and the numbered
fields, without a permutation oracle. -/
open SU8.Encoding
noncomputable section
namespace SU8.WireFormat
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {p : ℕ}
def get (v : Packets p) : Slot → Digit p
  | .full i j => v.1 i j
  | .two i j => v.2.1 i j
  | .three i j => v.2.2.1 i j
  | .angle i => v.2.2.2.1 i 0
  | .zz12 i => v.2.2.2.2.1 i 0
  | .zz13 i => v.2.2.2.2.2.1 i 0
  | .zz23 i => v.2.2.2.2.2.2 i 0

def put (f : Slot → Digit p) : Packets p :=
  (fun i j => f (.full i j),fun i j => f (.two i j),fun i j => f (.three i j),
    fun i _ => f (.angle i),fun i _ => f (.zz12 i),
    fun i _ => f (.zz13 i),fun i _ => f (.zz23 i))

def fields (v : Packets p) := get v ∘ slot
def fill (f : Fin 63 → Digit p) := put (f ∘ Slot.number)

theorem put_get (v : Packets p) : put (get v) = v := by
  rcases v with ⟨a,b,c,e,f,g,h⟩
  have one {n : ℕ} (x : Fin n → Fin 1 → Digit p) :
      (fun i (_ : Fin 1) => x i 0) = x := by
    funext i j;fin_cases j;rfl
  change (a,b,c,fun i (_ : Fin 1) => e i 0,fun i (_ : Fin 1) => f i 0,
    fun i (_ : Fin 1) => g i 0,fun i (_ : Fin 1) => h i 0) = _
  rw [one e,one f,one g,one h]

theorem get_put (f : Slot → Digit p) (s : Slot) : get (put f) s = f s := by
  cases s <;> rfl

theorem fill_fields (v : Packets p) : fill (fields v) = v := by
  have h : fields v ∘ Slot.number = get v := by
    funext s
    simp only [fields,Function.comp_apply,slot_number]
  rw [fill,h,put_get]

theorem fields_fill (f : Fin 63 → Digit p) : fields (fill f) = f := by
  funext i
  simp only [fields,fill,Function.comp_apply,get_put,number_slot]

theorem fields_injective : Function.Injective (fields (p:=p)) :=
  Function.LeftInverse.injective fill_fields

end SU8.WireFormat
