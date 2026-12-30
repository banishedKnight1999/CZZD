import SU8.IntegerDecode

/-! Store each partial product in an eight-by-eight array before the next
multiplication. Entry lookup never recomputes the previous product. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Encoding
open SU8.Proxy (G emb)
open scoped Kronecker ComplexConjugate
namespace SU8.IntegerVerifier
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {p n m j k : ℕ} {α β : Type}
def memo (x : Piece T) : Piece T :=
  let v := Vector.ofFn (fun i : Fin 8 =>
    Vector.ofFn (fun j : Fin 8 => x.num (index.symm i) (index.symm j)))
  ⟨Matrix.of (fun i j => v[(index i).val][(index j).val]),x.den⟩

theorem memo_eq (x : Piece T) : memo x = x := by
  cases x with
  | mk a b =>
    simp only [memo,Piece.mk.injEq,and_true]
    ext i j
    all_goals simp

def Piece.fast (x y : Piece T) := memo (x.mul y)

theorem Piece.fast_eq (x y : Piece T) : x.fast y = x.mul y := memo_eq _

def cached (v : Packets p) : Piece T :=
  let L := localNum v
  let A := fun i => pairG e12 (v.2.2.2.2.1 i)
  let B := fun i => pairG e13 (v.2.2.2.2.2.1 i)
  let C := fun i => pairG e23 (v.2.2.2.2.2.2 i)
  let E := fixedNum
  let p5 := (L 5).fast (((C 4).fast (B 3)).fast (A 4))
  let p4 := (p5.fast (L 4)).fast (((C 3).fast (B 2)).fast (A 3))
  let p3 := (p4.fast (L 3)).fast ((C 2).fast (A 2))
  let p2 := (p3.fast (L 2)).fast (((C 1).fast (B 1)).fast (A 1))
  let p1 := (p2.fast (L 1)).fast (((C 0).fast (B 0)).fast (A 0))
  let s8 := ((C 7).fast (B 6)).fast (A 5)
  let s7 := (s8.fast (L 7)).fast ((C 6).fast (B 5))
  let s6 := (s7.fast (L 6)).fast ((C 5).fast (B 4))
  (((L 8).fast s6).fast E).fast (p1.fast (L 0))

theorem cached_eq (v : Packets p) : cached v = evaluate v := by
  simp only [cached,evaluate,Piece.fast_eq]

def materialize (w : Code p) : Piece (Fin 8) :=
  let y := (cached w.2).change w.1
  ⟨y.num.submatrix index.symm index.symm,y.den⟩

theorem materialize_eq (w : Code p) : materialize w = integerGate w := by
  rw [materialize,cached_eq]
  rfl

end SU8.IntegerVerifier
