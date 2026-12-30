import SU8.IntegerLocals

/-! Assemble the 8 × 8 Gaussian numerator matrix and its positive
common denominator. The bound contains all forty-two factors and
the multiplier four from the two fixed gates. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Encoding
open SU8.Proxy (G emb)
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.IntegerVerifier
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {p n m j k : ℕ} {α β : Type}
def evaluate (v : Packets p) : Piece T :=
  let L := localNum v
  let A := fun i => pairG e12 (v.2.2.2.2.1 i)
  let B := fun i => pairG e13 (v.2.2.2.2.2.1 i)
  let C := fun i => pairG e23 (v.2.2.2.2.2.2 i)
  let E := fixedNum
  let p5 := (L 5).mul (((C 4).mul (B 3)).mul (A 4))
  let p4 := (p5.mul (L 4)).mul (((C 3).mul (B 2)).mul (A 3))
  let p3 := (p4.mul (L 3)).mul ((C 2).mul (A 2))
  let p2 := (p3.mul (L 2)).mul (((C 1).mul (B 1)).mul (A 1))
  let p1 := (p2.mul (L 1)).mul (((C 0).mul (B 0)).mul (A 0))
  let s8 := ((C 7).mul (B 6)).mul (A 5)
  let s7 := (s8.mul (L 7)).mul ((C 6).mul (B 5))
  let s6 := (s7.mul (L 6)).mul ((C 5).mul (B 4))
  (((L 8).mul s6).mul E).mul (p1.mul (L 0))

theorem evaluate_spec (v : Packets p) : Spec p 42 2 (evaluate v) (decode (table v)) := by
  have L := local_spec v
  have A (i : Fin 6) : Spec p 1 0 (pairG e12 (v.2.2.2.2.1 i)) (E12 ((table v).p12 i)) := by
    rw [edge12];exact pairG_spec _ _
  have B (i : Fin 7) : Spec p 1 0 (pairG e13 (v.2.2.2.2.2.1 i)) (E13 ((table v).p13 i)) := by
    rw [edge13];exact pairG_spec _ _
  have C (i : Fin 8) : Spec p 1 0 (pairG e23 (v.2.2.2.2.2.2 i)) (E23 ((table v).p23 i)) := by
    rw [edge23];exact pairG_spec _ _
  have E := fixed_spec p
  have p5 := (L 5).mul (((C 4).mul (B 3)).mul (A 4))
  have p4 := (p5.mul (L 4)).mul (((C 3).mul (B 2)).mul (A 3))
  have p3 := (p4.mul (L 3)).mul ((C 2).mul (A 2))
  have p2 := (p3.mul (L 2)).mul (((C 1).mul (B 1)).mul (A 1))
  have p1 := (p2.mul (L 1)).mul (((C 0).mul (B 0)).mul (A 0))
  have s8 := ((C 7).mul (B 6)).mul (A 5)
  have s7 := (s8.mul (L 7)).mul ((C 6).mul (B 5))
  have s6 := (s7.mul (L 6)).mul ((C 5).mul (B 4))
  rw [compensated_table]
  have h := (((L 8).mul s6).mul E).mul (p1.mul (L 0))
  exact h

def integerGate (w : Code p) : Piece (Fin 8) :=
  let y := (evaluate w.2).change w.1
  ⟨y.num.submatrix index.symm index.symm,y.den⟩

theorem integer_spec (w : Code p) : Spec p 42 2 (integerGate w) (output w) := by
  have h := (evaluate_spec w.2).change w.1
  exact ⟨h.pos,h.limit,Matrix.ext (fun i l =>
    congrArg (fun A : Gate => A (index.symm i) (index.symm l)) h.scaled)⟩

theorem integer_limit (w : Code p) :
    0 < (integerGate w).den ∧ (integerGate w).den ≤ 4*(4*radius p^2)^42 := by
  have h := integer_spec w
  exact ⟨h.pos,h.limit.trans_eq (by ring)⟩

end SU8.IntegerVerifier
