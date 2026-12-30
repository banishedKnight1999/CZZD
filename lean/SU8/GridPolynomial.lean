import SU8.NewtonCover
import SU8.DyadicDisk
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! A list of signed integer coefficients is the finite representation
used by the isolator. End zeros do not affect the represented polynomial. -/
open Polynomial SU8.BitCost SU8.RootFamily
noncomputable section
namespace SU8.Newton
set_option maxHeartbeats 900000

def poly : List ℤ → ℤ[X]
  | [] => 0
  | a::l => C a + X*poly l

def pack (p : ℤ[X]) (n : ℕ) := (List.range n).map p.coeff

theorem coeff_poly (l : List ℤ) (i : ℕ) :
    (poly l).coeff i = l[i]?.getD 0 := by
  induction l generalizing i with
  | nil => simp [poly]
  | cons a l ih =>
    cases i with
    | zero => simp [poly]
    | succ i => rw [poly,coeff_add,coeff_C,coeff_X_mul,ih];simp

theorem unpack {p : ℤ[X]} {n : ℕ} (h : p.natDegree < n) : poly (pack p n) = p := by
  ext i
  rw [coeff_poly,pack,List.getElem?_map]
  by_cases e : i < n
  · simp [List.getElem?_eq_getElem (show i < (List.range n).length by simpa using e)]
  · rw [List.getElem?_eq_none (show (List.range n).length ≤ i by simpa using le_of_not_gt e),
      coeff_eq_zero_of_natDegree_lt (h.trans_le (le_of_not_gt e))]
    rfl

theorem poly_degree (l : List ℤ) : (poly l).natDegree ≤ l.length := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_poly,List.getElem?_eq_none hi.le];rfl

theorem horner_eq (l : List ℤ) (x : ℝ) : eval x (liftZ (poly l)) = horner x l := by
  induction l with
  | nil => simp [liftZ,poly,horner]
  | cons a l ih =>
    unfold liftZ at *
    rw [poly,Polynomial.map_add,map_C,Polynomial.map_mul,map_X,eval_add,eval_mul,eval_C,
      eval_X,Int.coe_castRingHom,ih,horner]

theorem pack_nonzero {p : ℤ[X]} {n : ℕ} (hp : p ≠ 0) (hn : p.natDegree < n) :
    ∃ a ∈ pack p n, a ≠ 0 :=
  ⟨p.leadingCoeff,List.mem_map.mpr ⟨_,List.mem_range.mpr hn,rfl⟩,leadingCoeff_ne_zero.mpr hp⟩

theorem poly_nonzero {l : List ℤ} (h : ∃ a ∈ l, a ≠ 0) : poly l ≠ 0 := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
  intro h
  have hk := coeff_poly l i
  simp [h,hi] at hk
  exact e hk.symm

theorem represents {p : ℤ[X]} {x : ℝ} {v n : ℕ} (h : small p v) (hp : p ≠ 0)
    (hn : p.natDegree < n) (he : eval x (liftZ p) = 0) : presents v (pack p n) x := by
  refine ⟨?_,pack_nonzero hp hn,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact h i
  · rw [← horner_eq,unpack hn,he]

end SU8.Newton
