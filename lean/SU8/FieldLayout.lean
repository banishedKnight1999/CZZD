import SU8.CodeWord

/-! Field order of the stereographic word. Fields 3 and 4 are the
compensated Z angle and the Y angle, respectively. The mid-circuit
full gate occupies 34 through 36. -/
open SU8.Encoding
noncomputable section
namespace SU8.WireFormat
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {p : ℕ}
inductive Slot where
  | full : Fin 4 → Fin 3 → Slot
  | two : Fin 8 → Fin 2 → Slot
  | three : Fin 5 → Fin 2 → Slot
  | angle : Fin 4 → Slot
  | zz12 : Fin 6 → Slot
  | zz13 : Fin 7 → Slot
  | zz23 : Fin 8 → Slot
  deriving DecidableEq

def slot : Fin 63 → Slot :=
  ![.full 0 0,.full 0 1,.full 0 2,.angle 1,.angle 0,
    .two 0 0,.two 0 1,.two 1 0,.two 1 1,.two 2 0,.two 2 1,.two 3 0,.two 3 1,
    .two 4 0,.two 4 1,.two 5 0,.two 5 1,.two 6 0,.two 6 1,.two 7 0,.two 7 1,
    .full 2 0,.full 2 1,.full 2 2,.three 0 0,.three 0 1,.three 1 0,.three 1 1,
    .three 2 0,.three 2 1,.three 3 0,.three 3 1,.three 4 0,.three 4 1,
    .full 1 0,.full 1 1,.full 1 2,.angle 2,.angle 3,.full 3 0,.full 3 1,.full 3 2,
    .zz12 0,.zz13 0,.zz23 0,.zz12 1,.zz13 1,.zz23 1,.zz12 2,.zz23 2,
    .zz12 3,.zz13 2,.zz23 3,.zz12 4,.zz13 3,.zz23 4,
    .zz13 4,.zz23 5,.zz13 5,.zz23 6,
    .zz12 5,.zz13 6,.zz23 7]

def Slot.number : Slot → Fin 63
  | .full i j => (![![0,1,2],![34,35,36],![21,22,23],![39,40,41]] i) j
  | .two i j => (![![5,6],![7,8],![9,10],![11,12],![13,14],![15,16],![17,18],![19,20]] i) j
  | .three i j => (![![24,25],![26,27],![28,29],![30,31],![32,33]] i) j
  | .angle i => ![4,3,37,38] i
  | .zz12 i => ![42,45,48,50,53,60] i
  | .zz13 i => ![43,46,51,54,56,58,61] i
  | .zz23 i => ![44,47,49,52,55,57,59,62] i

theorem slot_number (s : Slot) : slot s.number = s := by
  cases s with
  | full i j => fin_cases i <;> fin_cases j <;> rfl
  | two i j => fin_cases i <;> fin_cases j <;> rfl
  | three i j => fin_cases i <;> fin_cases j <;> rfl
  | angle i => fin_cases i <;> rfl
  | zz12 i => fin_cases i <;> rfl
  | zz13 i => fin_cases i <;> rfl
  | zz23 i => fin_cases i <;> rfl

theorem number_slot (i : Fin 63) : (slot i).number = i := by
  fin_cases i <;> rfl

end SU8.WireFormat
