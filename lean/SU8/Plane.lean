import SU8.Graded

/-!
# Real first-moment plane (3.2)
The two column vectors span the exact transfer plane. The second
coordinate gives a regular section for the transverse vector, while
the point at infinity covers the entire exceptional input line.
-/
open SU8.Selection
noncomputable section
namespace SU8.Plane

abbrev V := Fin 3 → ℝ

def delta (X Z : V) := X 0 * Z 2 - X 2 * Z 0

def tau (X Z : V) (t : ℝ) : V := (2*t) • X + (1-t^2) • Z

def e (X Z : V) : V :=
  ![X 1*Z 2 - X 2*Z 1, X 2*Z 0 - X 0*Z 2, X 0*Z 1 - X 1*Z 0]

def h (X Z : V) (t : ℝ) : V :=
  ![tau X Z t 2, 0, -tau X Z t 0]

abbrev line (X Z : V) := Graded.pencil (fun _ => e X Z) (h X Z)

variable {X Z : V}

theorem e_mid (X Z : V) : e X Z 1 = -delta X Z := by
  simp [e,delta]

theorem e_nonzero (hd : delta X Z ≠ 0) : e X Z 1 ≠ 0 := by
  rw [e_mid]
  exact neg_ne_zero.mpr hd

theorem transverse (hd : delta X Z ≠ 0) (t : ℝ) :
    tau X Z t 0 ≠ 0 ∨ tau X Z t 2 ≠ 0 := by
  by_contra! h0
  have hx : (2*t) * delta X Z = 0 := by
    calc
      _ = tau X Z t 0 * Z 2 - tau X Z t 2 * Z 0 := by simp [tau,delta];ring
      _ = 0 := by rw [h0.1,h0.2];ring
  have hz : (1-t^2) * delta X Z = 0 := by
    calc
      _ = X 0 * tau X Z t 2 - X 2 * tau X Z t 0 := by simp [tau,delta];ring
      _ = 0 := by rw [h0.1,h0.2];ring
  have ht : t = 0 := by linarith [(mul_eq_zero.mp hx).resolve_right hd]
  simp [ht,hd] at hz

theorem h_nonzero (hd : delta X Z ≠ 0) (t : ℝ) : h X Z t ≠ 0 := by
  intro hz
  rcases transverse hd t with h0|h2
  · have hh := congrFun hz 2
    simp [h,h0] at hh
  · have hh := congrFun hz 0
    simp [h,h2] at hh

theorem e_orthogonal (X Z : V) (t : ℝ) : ∑ i, e X Z i * tau X Z t i = 0 := by
  simp [e,tau,Fin.sum_univ_succ]
  ring

theorem h_orthogonal (X Z : V) (t : ℝ) : ∑ i, h X Z t i * tau X Z t i = 0 := by
  simp [h,Fin.sum_univ_succ]
  ring

theorem orthogonal (X Z : V) (t : ℝ) (z : Option ℝ) :
    ∑ i, line X Z t z i * tau X Z t i = 0 := by
  cases z with
  | none => exact h_orthogonal X Z t
  | some z =>
    simp only [line, Graded.pencil,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,e_orthogonal,h_orthogonal,
      mul_zero,add_zero]

theorem nonzero (hd : delta X Z ≠ 0) (t : ℝ) (z : Option ℝ) :
    line X Z t z ≠ 0 := by
  cases z with
  | none => exact h_nonzero hd t
  | some z =>
    intro hz
    have hh := congrFun hz 1
    simp [line,Graded.pencil,h,e_nonzero hd] at hh

/-- If the middle coordinate vanishes, a vector in the plane is a multiple
of h. The two cases avoid dividing by a possibly zero coordinate. -/
theorem multiple (hd : delta X Z ≠ 0) (t : ℝ) (v : V)
    (hv : ∑ i, v i * tau X Z t i = 0) (hm : v 1 = 0) :
    ∃ b : ℝ, v = b • h X Z t := by
  simp [Fin.sum_univ_succ,hm] at hv
  rcases transverse hd t with h0|h2
  · refine ⟨-(v 2) / tau X Z t 0,?_⟩
    funext i
    fin_cases i <;> simp [h,hm] <;> field_simp
    linarith
  · refine ⟨v 0 / tau X Z t 2,?_⟩
    funext i
    fin_cases i <;> simp [h,hm] <;> field_simp
    linarith

theorem span (hd : delta X Z ≠ 0) (t : ℝ) (v : V)
    (hv : ∑ i, v i * tau X Z t i = 0) :
    ∃ a b : ℝ, v = a • e X Z + b • h X Z t := by
  let a := v 1 / e X Z 1
  have hm : (v - a • e X Z) 1 = 0 := by
    simp [a,div_mul_cancel₀ _ (e_nonzero hd)]
  have hp : ∑ i, (v - a • e X Z) i * tau X Z t i = 0 := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_assoc,
      Finset.sum_sub_distrib,← Finset.mul_sum,hv,e_orthogonal,mul_zero,sub_zero]
  obtain ⟨b,hb⟩ := multiple hd t _ hp hm
  exact ⟨a,b,(sub_eq_iff_eq_add'.mp hb)⟩

theorem parametrize {X Z : V} (hd : delta X Z ≠ 0) (t : ℝ) (x : S2)
    (hx : ∑ i, x.val i * tau X Z t i = 0) :
    ∃ z : Option ℝ, ∃ c : ℝ, c ≠ 0 ∧
      Graded.pencil (fun _ => e X Z) (h X Z) t z = c • x.val := by
  have hn : x.val ≠ 0 := by
    intro h0
    have hx' := x.property
    simp [h0] at hx'
  obtain ⟨a,b,he⟩ := span hd t x.val hx
  by_cases ha : a = 0
  · rw [ha,zero_smul,zero_add] at he
    have hb : b ≠ 0 := by
      intro hz
      exact hn (by rw [he,hz,zero_smul])
    refine ⟨none,b⁻¹,inv_ne_zero hb,?_⟩
    rw [he,inv_smul_smul₀ hb]
    rfl
  · refine ⟨some (b/a),a⁻¹,inv_ne_zero ha,?_⟩
    rw [he,smul_add,inv_smul_smul₀ ha,smul_smul,div_eq_inv_mul]
    rfl


/-- The chart is injective as a map of real projective lines, even when
the output spinor is a coordinate vector. -/
theorem injective (hd : delta X Z ≠ 0) (t : ℝ) (z w : Option ℝ) (a : ℝ)
    (ha : a ≠ 0) (he : line X Z t z = a • line X Z t w) : z = w := by
  have hm := congrFun he 1
  cases z <;> cases w
  · rfl
  · simp [line,Graded.pencil,h,e_nonzero hd,ha] at hm
    exact False.elim (e_nonzero hd hm)
  · simp [line,Graded.pencil,h,e_nonzero hd] at hm
  · rename_i u v
    have hc : a = 1 := by
      simp [line,Graded.pencil,h] at hm
      exact mul_right_cancel₀ (e_nonzero hd) (hm.symm.trans (one_mul _).symm)
    rw [hc,one_smul] at he
    change e X Z + u • h X Z t = e X Z + v • h X Z t at he
    have hh : (u-v) • h X Z t = 0 := by
      rw [sub_smul,add_left_cancel he,sub_self]
    have huv := (smul_eq_zero.mp hh).resolve_right (h_nonzero hd t)
    exact congrArg some (sub_eq_zero.mp huv)

theorem unit_direction (hd : delta X Z ≠ 0) (t : ℝ) (z : Option ℝ) :
    ∃ x : S2, ∃ a : ℝ, 0 < a ∧ line X Z t z = a • x.val ∧
      ∑ i, x.val i * tau X Z t i = 0 := by
  let v := line X Z t z
  have hp : 0 < ∑ i, (v i)^2 := by
    have hn := nonzero hd t z
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    refine Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ i,?_⟩
    exact sq_pos_of_ne_zero (show v i ≠ 0 from hi)
  let r := Real.sqrt (∑ i, (v i)^2)
  have hr : 0 < r := Real.sqrt_pos_of_pos hp
  have hunit : ∑ i, (r⁻¹ • v : V) i ^ 2 = 1 := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,inv_pow]
    rw [show r^2 = ∑ i, (v i)^2 from Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  refine ⟨⟨r⁻¹ • v,hunit⟩,r,hr,smul_inv_smul₀ hr.ne' v |>.symm,?_⟩
  change ∑ i, (r⁻¹ • v : V) i * tau X Z t i = 0
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  rw [show ∑ i, v i * tau X Z t i = 0 from orthogonal X Z t z,mul_zero]

theorem reverse_tau (X Z : V) {t : ℝ} (ht : t ≠ 0) :
    tau X Z (-1/t) = (-(1/t^2)) • tau X Z t := by
  funext i
  simp [tau]
  field_simp
  ring

theorem reverse_h (X Z : V) {t : ℝ} (ht : t ≠ 0) :
    h X Z (-1/t) = (-(1/t^2)) • h X Z t := by
  funext i
  fin_cases i <;> simp [h,reverse_tau X Z ht]

theorem reverse_finite (X Z : V) {t : ℝ} (ht : t ≠ 0) (b : ℝ) :
    line X Z (-1/t) (some (-(t^2)*b)) = line X Z t (some b) := by
  rw [line,Graded.pencil,reverse_h X Z ht,smul_smul,
    show -(t^2)*b * -(1/t^2) = b by field_simp]
  rfl

theorem reverse_infty (X Z : V) {t : ℝ} (ht : t ≠ 0) :
    line X Z (-1/t) none = (-(1/t^2)) • line X Z t none :=
  reverse_h X Z ht

open Polar.Poly in
theorem tau_degree (X Z : V) (i : Fin 3) : R 2 (fun t => tau X Z t i) := by
  have ht : R 2 (fun t => 2*t) := (R.const (d := 1) 2).mul R.id
  have hs : R 2 (fun t => 1-t^2) := (R.const 1).sub R.id.sq
  exact (ht.mul (R.const (d := 0) (X i))).add (hs.mul (R.const (d := 0) (Z i)))

open Polar.Poly in
theorem h_degree (X Z : V) (i : Fin 3) : R 2 (fun t => h X Z t i) := by
  fin_cases i
  · exact tau_degree X Z 2
  · exact R.const 0
  · exact (tau_degree X Z 0).neg



open SU8.Marker

theorem h_decompose (X Z : V) (t : ℝ) :
    h X Z t = tau X Z t 2 • (![1,0,0] : V) + (-tau X Z t 0) • (![0,0,1] : V) := by
  funext i
  fin_cases i <;> simp [h]

theorem h_mapped (X Z : V) (L : ℝ → V →ₗ[ℝ] M4)
    (hL : ∀ v, Polar.Poly.M 2 (fun t => L t v)) :
    Polar.Poly.M 4 (fun t => L t (h X Z t)) := by
  have h₂ := (hL ![1,0,0]).smul (Polar.Poly.Zc.real (tau_degree X Z 2))
  have h₀ := (hL ![0,0,1]).smul (Polar.Poly.Zc.real (tau_degree X Z 0).neg)
  simpa only [Complex.coe_smul,h_decompose,map_add,map_smul] using h₂.add h₀

/-- Linear data quadratic in the output parameter produce graded forms of
base degree two. The additional two degrees of h are included at infinity. -/
theorem graded (X Z : V) (L : ℝ → V →ₗ[ℝ] M4)
    (hL : ∀ v, Polar.Poly.M 2 (fun t => L t v)) :
    Graded.M 1 (fun t z => L t (line X Z t z)) := by
  have he : (fun t z => L t (line X Z t z)) =
      Graded.pencil (fun t => L t (e X Z)) (fun t => L t (h X Z t)) := by
    funext t z
    cases z <;> simp [line,Graded.pencil]
  rw [he]
  exact Graded.M.linear (hL _) (h_mapped X Z L hL)

end SU8.Plane

