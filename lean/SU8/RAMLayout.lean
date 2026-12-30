import SU8.RAMRows

/-! The parser and the fixed register layout agree component by component, including
the two public sizes and all locations beyond the matrix. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p₀ q₀ : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j p : ℕ}

open Cmd SU8.Generator
variable {s t : List Data} {w v : Word} {i o : Bool} {x y : ℕ}

open Board (Bus UnitOp Sheet cut)
open Serial (bits bits_length)
variable {f g : Bus} {B L N : ℕ}

open WireFormat (binary binary_length leader leader_length)
open Serial (packNat packQ qlength pack_length)

open Reply (Input)
open Serial (entries packet)
open UniformCompiler (registers keyAt)
theorem triple_at (q : ℚ) (t : Fin 3) : (triple q)[t.val]? = some (Net.component q t) := by
  fin_cases t <;> rfl

theorem parts_at {s : List ℚ} {q : ℚ} (e : s[j]? = some q) (t : Fin 3) :
    (parts s)[j*3+t.val]? = some (Net.component q t) := by
  induction s generalizing j with
  | nil => simp at e
  | cons q' s ih =>
    change (triple q' ++ parts s)[_]? = _
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at e
      rw [zero_mul,zero_add,List.getElem?_append_left (show t.val < (triple q').length from
        t.isLt),e,triple_at]
    | succ j =>
      rw [Nat.succ_mul,List.getElem?_append_right (by
        rw [show (triple q').length = 3 from rfl];omega),
        show (triple q').length = 3 from rfl,show j*3+3+t.val-3=j*3+t.val by omega]
      exact ih e

theorem entry_at (R : Input) (j : ℕ) (hj : j < 384) :
    (parts (entries R))[j]? = some (Net.source (packet R).length p R (keyAt (j+2))) := by
  let r : Fin 8 := ⟨j/48%8,Nat.mod_lt _ (by decide)⟩
  let k : Fin 8 := ⟨j/6%8,Nat.mod_lt _ (by decide)⟩
  let b := decide (j/3%2=1)
  let t : Fin 3 := ⟨j%3,Nat.mod_lt _ (by decide)⟩
  have e : (Serial.slot r k b).val * 3+t.val = j := by
    simp only [Serial.slot,r,k,b,t,Bool.toNat]
    by_cases d : j/3%2=1 <;> simp [d] <;> omega
  have a := parts_at (Serial.at_slot R r k b) t
  rw [e] at a
  exact a

theorem values_match (p : ℕ) (R : Input) :
    look (values p R) = registers (packet R).length p R := by
  funext i
  rw [look,registers]
  by_cases h : i < 386
  · rw [if_pos h]
    match i with
    | 0 =>
      have t : (packet R).length < 2^((packet R).length+p) :=
        (Nat.le_add_right _ _).trans_lt Nat.lt_two_pow_self
      rw [if_pos (by decide : 0 < 2),keyAt,Net.source,Board.cut_eq t]
      rfl
    | 1 =>
      have t : p < 2^((packet R).length+p) := (Nat.le_add_left _ _).trans_lt Nat.lt_two_pow_self
      rw [if_pos (by decide : 1 < 2),keyAt,Net.source,Board.cut_eq t]
      rfl
    | j+2 =>
      rw [values,List.getElem?_cons_succ,List.getElem?_cons_succ,
        entry_at (p:=p) R j (by omega),Option.getD_some,if_neg (by omega)]
      symm
      apply Board.cut_eq
      rw [keyAt,Net.source]
      refine (Net.component_bound (L:=(packet R).length) ?_ _).trans_lt
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      split
      · exact (Serial.packet_bound R _ _).2
      exact (Serial.packet_bound R _ _).1
  rw [if_neg h,List.getElem?_eq_none (by rw [values_length];omega)]
  rfl

theorem values_small (p : ℕ) (R : Input) (h : (packet R).length+p+2 ≤ B) :
    Small B (values p R) := by
  intro j
  rw [values_match,registers]
  split
  · refine (width_le (Nat.mod_lt _ (by positivity))).trans ?_
    split <;> omega
  rw [show width 0 = 1 by simp [width]]
  omega

end SU8.RAM
