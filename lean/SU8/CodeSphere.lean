import SU8.Budget
import SU8.PhysicalParameters

/-! A finite stereographic grid on all three parameter spheres.
The chord identity gives a global bound without differentiating the decoder. -/
open SU8.PhysicalAudit SU8.Budget Finset
noncomputable section
namespace SU8.Encoding

def radius (p : ℕ) : ℤ := 2^(p+8)-1
abbrev Digit (p : ℕ) := ↥(Set.Icc (-(radius p)) (radius p))
abbrev Block (p d : ℕ) := Fin d → Digit p
variable {d p : ℕ}

def norm2 (u : Fin d → ℝ) := ∑ i, u i ^ 2
def point (u : Fin d → ℝ) : Sphere d :=
  ⟨Fin.cons ((1-norm2 u)/(1+norm2 u)) (fun i => 2*u i/(1+norm2 u)),by
    rw [Fin.sum_univ_succ]
    simpa [norm2] using chart_unit u 1 one_pos⟩
def scaled (t : Block p d) : Fin d → ℝ := fun i => ((t i).val:ℝ)/denom p
def decodePoint (t : Block p d) : Sphere d := point (scaled t)
def err (s : ℝ) (x y : Sphere d) := ∑ j, (s*x.val j - y.val j)^2

theorem chord (u v : Fin d → ℝ) :
    err 1 (point u) (point v) =
      4 * (∑ i, (u i - v i)^2) / ((1+norm2 u)*(1+norm2 v)) := by
  let a := 1+norm2 u
  let b := 1+norm2 v
  have hu : 0 ≤ norm2 u := sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ norm2 v := sum_nonneg fun _ _ => sq_nonneg _
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  let c := ∑ i, u i * v i
  have h (x y : ℝ) : ∑ i, (x*u i - y*v i)^2 =
      x^2*norm2 u + y^2*norm2 v - 2*x*y*c := by
    simp only [norm2,c,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl; intro i _; ring
  have e : ∑ i, (u i - v i)^2 = norm2 u + norm2 v - 2*c := by
    simpa using h 1 1
  rw [err,Fin.sum_univ_succ,e]
  simp only [point, Fin.cons_zero,Fin.cons_succ,one_mul]
  have hx (i : Fin d) : 2*u i/(1+norm2 u) - 2*v i/(1+norm2 v) =
      (2/a)*u i - (2/b)*v i := by unfold a b; ring
  simp_rw [hx]
  rw [h]
  unfold a b at *
  field_simp
  ring

theorem round_pos (p : ℕ) (x : Sphere d) (hx : 0 ≤ x.val 0) :
    ∃ t : Block p d, err 1 (decodePoint t) x ≤ (d:ℝ)/denom p ^ 2 := by
  let v := fun i : Fin d => x.val i.succ
  let u := fun i => v i / (1+x.val 0)
  have hu : x.val 0 ^ 2 + ∑ i, v i ^ 2 = 1 := by
    have a := x.property
    rw [Fin.sum_univ_succ] at a;exact a
  have hb := chart_ball v _ hx hu
  have lo (i : Fin d) : |u i| ≤ 1 := by
    have hh : u i ^ 2 ≤ 1 :=
      (single_le_sum (f:=fun j => u j^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans hb
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  let t : Block p d := fun i => ⟨nearest (denom p*u i),field_range p _ (lo i)⟩
  have inv : point u = x := by
    have a := chart_roundtrip v _ hx hu
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero => exact a.1
    | succ i => exact a.2 i
  refine ⟨t,?_⟩
  rw [← inv,decodePoint,chord]
  have hn := denom_pos p
  have ha : 0 ≤ norm2 (scaled t) := sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ norm2 u := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : 1 ≤ (1 + norm2 (scaled t)) * (1 + norm2 u) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have er : ∑ i, (scaled t i - u i)^2 ≤ (d:ℝ) / (4 * denom p ^ 2) := chart_rounding p u
  apply (div_le_self (by positivity) h1).trans
  exact (mul_le_mul_of_nonneg_left er (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

theorem round_sphere (p : ℕ) (x : Sphere d) :
    ∃ (t : Block p d) (s : ℝ), (s=1 ∨ s= -1) ∧
    err s (decodePoint t) x ≤ (d:ℝ)/denom p ^ 2 := by
  by_cases h : 0 ≤ x.val 0
  · obtain ⟨t,ht⟩ := round_pos p x h
    exact ⟨t,1,Or.inl rfl,ht⟩
  let y : Sphere d := ⟨-x.val,by simpa using x.property⟩
  obtain ⟨t,ht⟩ := round_pos p y (by change 0 ≤ -x.val 0; linarith)
  refine ⟨t,-1,Or.inr rfl,?_⟩
  have hh : err (-1) (decodePoint t) x = err 1 (decodePoint t) y := by
    apply sum_congr rfl; intro i _
    simp only [y,Pi.neg_apply]; ring
  rwa [hh]

end SU8.Encoding
