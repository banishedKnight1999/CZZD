import SU8.ProgramInputs

/-! Recover the real roots from a family of isolated complex disks.
A nonreal root has a distinct conjugate in the same polynomial. -/
open Polynomial SU8.RootFamily SU8.Refinement
noncomputable section
namespace SU8.IsolationDisk
set_option maxHeartbeats 900000

structure Disk where
  re : ℚ
  im : ℚ
  radius : ℚ
  centre : ℕ → ℚ

def base (a : Disk) : ℂ := ⟨a.re,a.im⟩
def meets (a : Disk) : Bool := decide (|a.im| ≤ a.radius)

def zeroAt (p : ℤ[X]) (z : ℂ) := eval₂ (Int.castRingHom ℂ) z p = 0

theorem conjugate {p : ℤ[X]} {z : ℂ} (h : zeroAt p z) : zeroAt p (starRingEnd ℂ z) := by
  have e := congrArg (starRingEnd ℂ) h
  rw [hom_eval₂,map_zero] at e
  have t : (starRingEnd ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ := Subsingleton.elim _ _
  rw [t] at e
  exact e

theorem real_zero (p : ℤ[X]) (x : ℝ) : zeroAt p x ↔ value p x = 0 := by
  have u : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := Subsingleton.elim _ _
  rw [value,← map_eq_zero_iff Complex.ofRealHom Complex.ofRealHom.injective,
    hom_eval₂,u]
  rfl

structure Isolates (p : ℤ[X]) (a : Disk) (z : ℂ) : Prop where
  root : zeroAt p z
  inside : dist (base a) z ≤ a.radius
  separated : ∀ w, zeroAt p w → w ≠ z → 64*(p.natDegree : ℝ)*a.radius < dist w z
  refine : ∀ κ : ℕ, |(a.centre κ:ℝ)-z.re| ≤ 1/2^κ

variable {p : ℤ[X]} {a b : Disk} {z w : ℂ}

theorem Isolates.margin (e : Isolates p a z) (hp : 0 < p.natDegree)
    (hw : zeroAt p w) (hwz : w ≠ z) : 4*(a.radius : ℝ) < dist w z := by
  have pos := (dist_nonneg (x:=base a) (y:=z)).trans e.inside
  have n : (1:ℝ) ≤ p.natDegree := by exact_mod_cast hp
  exact (mul_le_mul_of_nonneg_right (by linarith) pos).trans_lt (e.separated w hw hwz)

theorem Isolates.test (e : Isolates p a z) (hp : 0 < p.natDegree) :
    meets a = true ↔ z.im = 0 := by
  have h := (Complex.abs_im_le_norm (base a - z)).trans (show ‖base a - z‖ ≤ _ from e.inside)
  rw [Complex.sub_im] at h
  change |(a.im:ℝ) - z.im| ≤ (a.radius:ℝ) at h
  rw [meets,decide_eq_true_eq]
  constructor
  · intro u
    by_contra bad
    have d := e.margin hp (conjugate e.root) (mt Complex.conj_eq_iff_im.mp bad)
    rw [Complex.dist_conj_self] at d
    have t : |(a.im:ℝ)| ≤ (a.radius:ℝ) := by exact_mod_cast u
    rcases abs_cases z.im with ⟨h₀,_⟩|⟨h₀,_⟩ <;>
      linarith [abs_le.mp h,abs_le.mp t]
  · intro u
    rw [u,sub_zero] at h
    exact_mod_cast h

theorem Isolates.re_error (e : Isolates p a z) :
    |(a.re:ℝ) - z.re| ≤ (a.radius:ℝ) := by
  exact (Complex.abs_re_le_norm (base a - z)).trans e.inside

theorem real_axis {x : ℂ} (hx : x.im = 0) : (x.re:ℂ) = x :=
  Complex.ext rfl hx.symm

theorem strictly (e : Isolates p a z) (f : Isolates p b w)
    (hp : 0 < p.natDegree) (hz : z.im = 0) (hw : w.im = 0) (hne : z ≠ w)
    (hab : a.re ≤ b.re) : z.re < w.re := by
  have a₀ := e.margin hp f.root hne.symm
  have b₀ := f.margin hp e.root hne
  have eq : dist w z = |w.re-z.re| := by
    calc
      dist w z = dist (w.re:ℂ) (z.re:ℂ) := by
        rw [real_axis hw,real_axis hz]
      _ = _ := by rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [dist_comm,eq] at b₀
  rw [eq] at a₀
  by_contra! bad
  rw [abs_of_nonpos (sub_nonpos.mpr bad)] at a₀ b₀
  have t : (a.re:ℝ) ≤ b.re := by exact_mod_cast hab
  linarith [abs_le.mp e.re_error,abs_le.mp f.re_error]

end SU8.IsolationDisk
