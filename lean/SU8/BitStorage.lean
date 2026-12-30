import SU8.BitMeter
import SU8.PointerHeap

/-! A location holds the two child addresses, one bit per offset. Writing a fresh
location leaves every earlier location unchanged. -/
namespace SU8.BitRAM
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open RAM (Word)
open Generator (width width_pos width_mono)
open IndexBits (code)

open Code
variable {p q r : Code} {a b c d : State} {Γ : List Code} {m n k j B : ℕ}
variable {i o side : Bool} {w v t x y z s : Word} {u : Memory} {f : Ports}

def Reads (u : Memory) (w : Word) (side : Bool) (k : ℕ) (v : Word) :=
  ∀ j, u w (k+j) side = v[j]?

theorem Reads.head (e : Reads u w side k (i::v)) : u w k side = some i := e 0

theorem Reads.tail (e : Reads u w side k (i::v)) : Reads u w side (k+1) v := by
  intro j
  rw [show k+1+j=k+(j+1) by omega,e]
  rfl

def plant (w : Word) (side : Bool) : Word → ℕ → Memory → Memory
  | [],_,u => u
  | b::t,k,u => plant w side t (k+1) (put u w k side b)

theorem plant_before (w v : Word) (side : Bool) (e : j < k) (u : Memory) :
    plant w side v k u w j side = u w j side := by
  induction v generalizing k u with
  | nil => rfl
  | cons b v ih =>
    rw [plant,ih (by omega),put,if_neg (by simp [ne_of_gt e])]

theorem plant_other (w v : Word) (e : w ≠ x ∨ side ≠ i) (u : Memory) (k j : ℕ) :
    plant w side v k u x j i = u x j i := by
  induction v generalizing k u with
  | nil => rfl
  | cons b v ih =>
    rw [plant,ih,put,if_neg]
    tauto

theorem plant_get (v : Word) (e : Reads u w side k []) :
    Reads (plant w side v k u) w side k v := by
  induction v generalizing k u with
  | nil => exact e
  | cons b v ih =>
    rw [plant]
    have d : Reads (put u w k side b) w side (k+1) [] := by
      intro j
      rw [put,if_neg (by omega),show k+1+j=k+(j+1) by omega,e]
      rfl
    intro j
    cases j with
    | zero =>
      rw [Nat.add_zero,plant_before _ _ _ (by omega),put,if_pos (by simp)]
      rfl
    | succ j =>
      rw [show k+(j+1)=k+1+j by omega,ih d]
      rfl

def link (u : Memory) (w x y : Word) := plant w true y 0 (plant w false x 0 u)

theorem linked_left (e : Reads u w false 0 []) :
    Reads (link u w x y) w false 0 x := by
  intro j
  rw [link,plant_other _ _ (Or.inr (by decide)),plant_get x e]

theorem linked_right (e : Reads u w true 0 []) :
    Reads (link u w x y) w true 0 y := by
  apply plant_get
  intro j
  rw [plant_other _ _ (Or.inr (by decide)),e]

theorem linked_other (h : w ≠ t) :
    link u w x y t j side = u t j side := by
  rw [link,plant_other _ _ (Or.inl h),plant_other _ _ (Or.inl h)]

end SU8.BitRAM
