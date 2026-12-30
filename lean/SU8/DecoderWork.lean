import SU8.CoordinateWork
import SU8.IntegerDecode

/-! Variable-width integer products follow the same fixed schedule
as the exact matrix specification. -/
open SU8.Circuit SU8.IntegerVerifier SU8.Encoding SU8.Word
open SU8.Proxy (G)
open Matrix SU8.Reconstruct
open scoped Kronecker
noncomputable section
namespace SU8.VerificationCost
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {S : Stage} {p : S.Shape → ℕ} {m n : ℕ} {α β : Type}
structure Blocks (S : Stage) (p : S.Shape → ℕ)
    (v : ∀ i, S.In i → Packets (p i)) : Prop where
  full : ∀ j, Access S p (fun i x => (v i x).1 j)
  two : ∀ j, Access S p (fun i x => (v i x).2.1 j)
  three : ∀ j, Access S p (fun i x => (v i x).2.2.1 j)
  angles : ∀ j, Access S p (fun i x => (v i x).2.2.2.1 j)
  p12 : ∀ j, Access S p (fun i x => (v i x).2.2.2.2.1 j)
  p13 : ∀ j, Access S p (fun i x => (v i x).2.2.2.2.2.1 j)
  p23 : ∀ j, Access S p (fun i x => (v i x).2.2.2.2.2.2 j)

variable {v : ∀ i, S.In i → Packets (p i)} {w : ∀ i, S.In i → Code (p i)}

theorem Blocks.local (h : Blocks S p v) (u : Linear S p) (j : Fin 9) :
    Ready S (fun i x => localNum (v i x) j) := by
  fin_cases j <;> simp [localNum]
  · exact (full_cost (h.full 0) u).kron ((red_cost (h.two 0) u).kron (red_cost (h.three 0) u))
  · exact (Ready.constant S idleG).kron ((red_cost (h.two 1) u).kron (red_cost (h.three 1) u))
  · exact (Ready.constant S idleG).kron ((red_cost (h.two 2) u).kron (red_cost (h.three 2) u))
  · exact (Ready.constant S middleNum).kron ((red_cost (h.two 3) u).kron (red_cost (h.three 3) u))
  · exact (Ready.constant S idleG).kron ((red_cost (h.two 4) u).kron (red_cost (h.three 4) u))
  · exact (Ready.constant S middleNum).kron ((red_cost (h.two 5) u).kron (full_cost (h.full 1) u))
  · exact (Ready.constant S idleG).kron ((red_cost (h.two 6) u).kron (y_cost (h.angles 2) u))
  · exact (Ready.constant S idleG).kron ((red_cost (h.two 7) u).kron (y_cost (h.angles 3) u))
  · exact ((y_cost (h.angles 0) u).mul (z_cost (h.angles 1) u)).kron ((full_cost (h.full 2) u).kron (full_cost (h.full 3) u))

theorem Blocks.evaluate (h : Blocks S p v) (u : Linear S p) :
    Ready S (fun i x => SU8.IntegerVerifier.evaluate (v i x)) := by
  have L := h.local u
  have A := fun j => edge_cost (h.p12 j) u e12
  have B := fun j => edge_cost (h.p13 j) u e13
  have C := fun j => edge_cost (h.p23 j) u e23
  have E := Ready.constant S fixedNum
  have p5 := (L 5).mul (((C 4).mul (B 3)).mul (A 4))
  have p4 := (p5.mul (L 4)).mul (((C 3).mul (B 2)).mul (A 3))
  have p3 := (p4.mul (L 3)).mul ((C 2).mul (A 2))
  have p2 := (p3.mul (L 2)).mul (((C 1).mul (B 1)).mul (A 1))
  have p1 := (p2.mul (L 1)).mul (((C 0).mul (B 0)).mul (A 0))
  have s8 := ((C 7).mul (B 6)).mul (A 5)
  have s7 := (s8.mul (L 7)).mul ((C 6).mul (B 5))
  have s6 := (s7.mul (L 6)).mul ((C 5).mul (B 4))
  have result := (((L 8).mul s6).mul E).mul (p1.mul (L 0))
  exact result

structure Printable (S : Stage) (p : S.Shape → ℕ)
    (w : ∀ i, S.In i → Code (p i)) : Prop where
  sign : SU8.Circuit.B S (fun i x => (w i x).1)
  blocks : Blocks S p (fun i x => (w i x).2)

theorem Printable.ready (h : Printable S p w) (u : Linear S p) :
    Ready S (fun i x => integerGate (w i x)) :=
  let e := (h.blocks.evaluate u).change h.sign
  ⟨fun j k => e.num (SU8.PhysicalAudit.index.symm j) (SU8.PhysicalAudit.index.symm k),e.den⟩

end SU8.VerificationCost
