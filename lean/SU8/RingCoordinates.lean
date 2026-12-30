import SU8.ComplexCoordinates

/-! Ring operations, finite sums and finite products of
real or complex registers. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

variable {D H J α β γ : Type} {F : Domain D} {G : Domain H} {e : D → H}

class Arithmetic (α : Type) [Ring α] [Coordinates α] : Prop where
  zero : ∀ {D} (F : Domain D), Ok F (fun _ => (0:α))
  one : ∀ {D} (F : Domain D), Ok F (fun _ => (1:α))
  add : ∀ {D} {F : Domain D} {a b : D → α}, Ok F a → Ok F b → Ok F (fun d => a d+b d)
  neg : ∀ {D} {F : Domain D} {a : D → α}, Ok F a → Ok F (fun d => -a d)
  mul : ∀ {D} {F : Domain D} {a b : D → α}, Ok F a → Ok F b → Ok F (fun d => a d*b d)

instance realArithmetic : Arithmetic ℝ where
  zero F := Reg.zero F
  one F := Reg.one F
  add a b := a.real.add b.real
  neg a := a.real.neg
  mul a b := a.real.mul b.real

instance complexArithmetic : Arithmetic ℂ where
  zero F := ⟨Reg.zero F,Reg.zero F⟩
  one F := ⟨Reg.one F,Reg.zero F⟩
  add := Ok.cadd
  neg := Ok.cneg
  mul := Ok.cmul

section Sum
variable [Ring α] [Coordinates α] [Arithmetic α] {a b : D → α}

theorem Ok.zero (F : Domain D) (α : Type) [Ring α] [Coordinates α] [Arithmetic α] :
    Ok F (fun _ => (0:α)) := Arithmetic.zero F
theorem Ok.one (F : Domain D) (α : Type) [Ring α] [Coordinates α] [Arithmetic α] :
    Ok F (fun _ => (1:α)) := Arithmetic.one F
theorem Ok.add (h : Ok F a) (g : Ok F b) : Ok F (fun d => a d+b d) := Arithmetic.add h g
theorem Ok.neg (h : Ok F a) : Ok F (fun d => -a d) := Arithmetic.neg h
theorem Ok.mul (h : Ok F a) (g : Ok F b) : Ok F (fun d => a d*b d) := Arithmetic.mul h g
theorem Ok.sub (h : Ok F a) (g : Ok F b) : Ok F (fun d => a d-b d) :=
  (h.add g.neg).congr fun _ => (sub_eq_add_neg _ _).symm

theorem Ok.pow (h : Ok F a) (n : ℕ) : Ok F (fun d => a d^n) := by
  induction n with
  | zero => simpa using Ok.one F α
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem Ok.int (F : Domain D) (α : Type) [Ring α] [Coordinates α] [Arithmetic α] (n : ℕ) :
    Ok F (fun _ => (n:α)) := by
  induction n with
  | zero => simpa using Ok.zero F α
  | succ n ih => simpa using ih.add (Ok.one F α)

theorem Ok.sum (s : Finset H) {v : H → D → α} (g : ∀ j ∈ s, Ok F (v j)) :
    Ok F (fun d => ∑ j ∈ s, v j d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ok.zero F α
  | @insert j s e ih =>
    simp only [Finset.sum_insert e]
    exact (g j (by simp)).add (ih fun k hk => g k (Finset.mem_insert_of_mem hk))

end Sum

theorem Ok.prod [CommRing α] [Coordinates α] [Arithmetic α]
    (s : Finset H) {v : H → D → α} (g : ∀ j ∈ s, Ok F (v j)) :
    Ok F (fun d => ∏ j ∈ s, v j d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ok.one F α
  | @insert j s e ih =>
    simp only [Finset.prod_insert e]
    exact (g j (by simp)).mul (ih fun k hk => g k (Finset.mem_insert_of_mem hk))

end SU8.SignTable
