import SU8.BranchOrders

/-! Appendix C.2, rank drop. A change of basis with first column v
makes the first row and column multiples of x. The top left entry
is a multiple of x². This also covers the lower-rank case. -/
open Matrix
noncomputable section
namespace SU8.GramDrop
set_option maxHeartbeats 1000000

abbrev M (R : Type) := Matrix (Fin 3) (Fin 3) R
variable {R : Type} [CommRing R]

def G (N : M R) := (N*Nᵀ-Nᵀ*N).det

theorem det_double (x : R) (C : M R) (a : x^2 ∣ C 0 0)
    (b : ∀ i, x ∣ C 0 i) (c : ∀ i, x ∣ C i 0) : x^2 ∣ C.det := by
  rw [det_fin_three]
  have u (j : Fin 3) (k : R) : x^2 ∣ C 0 j * C 1 0 * k :=
    dvd_mul_of_dvd_left (by rw [sq];exact mul_dvd_mul (b j) (c 1)) _
  have v (j : Fin 3) (k : R) : x^2 ∣ C 0 j * k * C 2 0 := by
    rw [sq];exact mul_dvd_mul (dvd_mul_of_dvd_left (b j) _) (c 2)
  have d (k l : R) : x^2 ∣ C 0 0 * k * l := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left a _) _
  exact dvd_sub (dvd_add (dvd_add (dvd_sub (dvd_sub (d _ _) (d _ _))
    (u _ _)) (v _ _)) (u _ _)) (v _ _)

theorem gram_entries {x : R} (A : M R) (h : ∀ i, x ∣ A i 0) :
    x^2 ∣ (Aᵀ*A) 0 0 ∧ (∀ i, x ∣ (Aᵀ*A) 0 i) ∧ (∀ i, x ∣ (Aᵀ*A) i 0) := by
  constructor
  · rw [mul_apply,sq]
    exact Finset.dvd_sum (fun j _ => mul_dvd_mul (h j) (h j))
  constructor
  · intro i;rw [mul_apply];exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_left (h j) _)
  · intro i;rw [mul_apply];exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (h j) _)

theorem rank_drop {x : R} (N B : M R) (hu : IsUnit B.det)
    (a : ∀ i, x ∣ (N*B) i 0) (b : ∀ i, x ∣ (Nᵀ*B) i 0) : x^2 ∣ G N := by
  obtain ⟨aa,ab,ac⟩ := gram_entries _ a
  obtain ⟨ba,bb,bc⟩ := gram_entries _ b
  have h := det_double x ((Nᵀ*B)ᵀ*(Nᵀ*B) - (N*B)ᵀ*(N*B))
    (dvd_sub ba aa) (fun i => dvd_sub (bb i) (ab i)) (fun i => dvd_sub (bc i) (ac i))
  rw [transpose_mul,transpose_transpose,transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_sub,← Matrix.mul_assoc N,← Matrix.mul_assoc Nᵀ,← Matrix.sub_mul,
    Matrix.det_mul, Matrix.det_mul,Matrix.det_transpose,hu.dvd_mul_left,hu.dvd_mul_right] at h
  exact h

theorem basis {K : Type} [Field K] {v : Fin 3 → K} (hv : v ≠ 0) :
    ∃ B : M K, B.det ≠ 0 ∧ ∀ i, B i 0 = v i := by
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · have h2 : v 2 ≠ 0 := fun hh => hv (by ext i;fin_cases i <;> simp [h0,h1,hh])
      refine ⟨!![v 0,1,0;v 1,0,1;v 2,0,0],by simp [det_fin_three,h2],?_⟩
      intro i;fin_cases i <;> rfl
    · refine ⟨!![v 0,0,1;v 1,0,0;v 2,1,0],by simp [det_fin_three,h1],?_⟩
      intro i;fin_cases i <;> rfl
  · refine ⟨!![v 0,0,0;v 1,1,0;v 2,0,1],by simp [det_fin_three,h0],?_⟩
    intro i;fin_cases i <;> rfl

theorem constant_kernel {K : Type} [Field K] {N : M K} {a b : Fin 3 → K}
    (h : ∀ i j, N i j = a i * b j) :
    ∃ B : M K, B.det ≠ 0 ∧ (∀ i, (N*B) i 0 = 0) ∧ (∀ i, (Nᵀ*B) i 0 = 0) := by
  let T : M K := Matrix.of ![a,b,0]
  have ht : T.det = 0 := by simp [T,det_fin_three]
  obtain ⟨v,hv,he⟩ := exists_mulVec_eq_zero_iff.mpr ht
  have ha : ∑ j, a j * v j = 0 := congrFun he 0
  have hb : ∑ j, b j * v j = 0 := congrFun he 1
  obtain ⟨B,hu,c⟩ := basis hv
  refine ⟨B,hu,?_,?_⟩
  · intro i; simp only [mul_apply,h,c,mul_assoc,← Finset.mul_sum,hb,mul_zero]
  · intro i
    simp only [mul_apply,transpose_apply,h,c]
    simp_rw [mul_comm _ (b i),mul_assoc]
    rw [← Finset.mul_sum,ha,mul_zero]

end SU8.GramDrop
