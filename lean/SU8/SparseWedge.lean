import SU8.PolarChange

/-! The exterior basis has two nonzero pairs per matrix. Expanding
these pairs avoids forming dense products in the finite check. -/
open Matrix SU8.PolarPolynomial
noncomputable section
namespace SU8.SparseWedge
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

structure Entry (R : Type) where
  r : Fin 4
  s : Fin 4
  v : R

abbrev Band (R : Type) := Fin 3 → Entry R × Entry R
variable {R S : Type} [CommRing R] [CommRing S]

def slot (r s : Fin 4) (x : R) : M 4 R := fun i j =>
  if i = r then (if j = s then x else 0) else 0
def skew (e : Entry R) := slot e.r e.s e.v - slot e.s e.r e.v
def dense (l : Band R) : Family R := fun i => skew (l i).1 + skew (l i).2

theorem slot_mul (r s : Fin 4) (x : R) (A : M 4 R) (i j : Fin 4) :
    (slot r s x * A) i j = if i = r then x * A s j else 0 := by
  rw [mul_apply]
  by_cases he : i = r <;> simp [slot,he,ite_mul]

theorem transpose_slot (r s : Fin 4) (x : R) : (slot r s x)ᵀ = slot s r x := by
  ext i j
  simp only [transpose_apply,slot]
  split_ifs <;> rfl

theorem pair_trace (k l r s : Fin 4) (y x : R) (A B : M 4 R) :
    ((slot k l y)ᵀ * Aᵀ * slot r s x * B).trace = y*(A r k*(x*B s l)) := by
  rw [transpose_slot,Matrix.mul_assoc,Matrix.mul_assoc]
  simp only [trace,diag_apply,slot_mul]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _),mul_apply]
  simp [slot_mul,mul_ite]

def piece (a b : Entry R) (A B : M 4 R) :=
  (a.v*b.v)*((A a.r b.r*B a.s b.s-A a.s b.r*B a.r b.s) -
    (A a.r b.s*B a.s b.r-A a.s b.s*B a.r b.r))

theorem pair_eq (a b : Entry R) (A B : M 4 R) :
    ((skew b)ᵀ * Aᵀ * skew a * B).trace = piece a b A B := by
  simp only [skew,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,pair_trace,piece]
  ring

def contraction (u v : Band R) (A B : M 4 R) : M 3 R := fun i j =>
  let a := u i
  let b := v j
  half R ^ 2 * ((piece a.1 b.1 A B + piece a.2 b.1 A B) +
                 (piece a.1 b.2 A B + piece a.2 b.2 A B))

theorem contraction_eq (u v : Band R) (A B : M 4 R) :
    contraction u v A B = wedge (dense u) (dense v) A B := by
  ext i j
  simp only [wedge,dense,transpose_add,Matrix.add_mul,Matrix.mul_add,trace_add,
    pair_eq,contraction]
  ring

def send (φ : R →+* S) (e : Entry R) : Entry S := ⟨e.r,e.s,φ e.v⟩
def transport (φ : R →+* S) (l : Band R) : Band S :=
  fun i => (send φ (l i).1,send φ (l i).2)

theorem slot_map (φ : R →+* S) (r s : Fin 4) (x : R) :
    φ.mapMatrix (slot r s x) = slot r s (φ x) := by
  ext i j
  simp [slot,apply_ite φ]

theorem dense_map (φ : R →+* S) (l : Band R) :
    family φ (dense l) = dense (transport φ l) := by
  funext i
  simp only [family,dense,skew,map_add,map_sub,slot_map,transport,send]

end SU8.SparseWedge
