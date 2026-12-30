import SU8.PaperSigns
import SU8.PaperInput

/-! Integer sign selection.  Compare squared Gaussian norms before
dividing by the common scale.  No real comparisons are required. -/
open Matrix SU8.Proxy SU8.PaperSigns
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.IntegerSigns
set_option maxHeartbeats 1200000
variable {n : ℕ}

def shaped (p : ℕ) (L : Mat G n) (a : Fin (n+1) → G) :=
  (2:G)^(p+54) • (1 : Mat G n) + diagonal a * L
def weight (p : ℕ) (L : Mat G n) (a : Fin (n+1) → G) := (shaped p L a).det.norm
def prefer (p : ℕ) (L : Mat G n) (a : Fin (n+1) → G) (i : Fin (n+1)) :=
  if weight p L (Function.update a i (-1)) ≤ weight p L (Function.update a i 1)
    then (1:G) else -1
def run (p : ℕ) (L : Mat G n) : ℕ → Fin (n+1) → G
  | 0 => 0
  | j+1 => if h : j < n+1 then
      let a := run p L j
      Function.update a ⟨j,h⟩ (prefer p L a ⟨j,h⟩)
    else run p L j
def pick (p : ℕ) (L : Mat G n) (i : Fin (n+1)) : Bool := decide (run p L (n+1) i = 1)

variable {p : ℕ} {L : Mat G n} {C : M n}

theorem image (hL : emb.mapMatrix L = (2:ℂ)^(p+54) • C) (a : Fin (n+1) → G) :
    emb.mapMatrix (shaped p L a) = (2:ℂ)^(p+54) • Proxy.chart C (emb ∘ a) := by
  have d : emb.mapMatrix (diagonal a) = diagonal (emb ∘ a) := by
    ext i j;by_cases e : i=j <;> simp [RingHom.mapMatrix_apply,diagonal_apply,e]
  rw [shaped,map_add,map_scalar,map_pow,map_ofNat,map_one,map_mul,d,hL,Matrix.mul_smul,
    Proxy.chart,smul_add]

theorem weight_eq (hL : emb.mapMatrix L = (2:ℂ)^(p+54) • C) (a : Fin (n+1) → G) :
    (weight p L a : ℝ) =
     (‖((2:ℂ)^(p+54))^Fintype.card (Fin (n+1))‖ *
      ‖(Proxy.chart C (emb ∘ a)).det‖)^2 := by
  rw [weight,GaussianInt.intCast_real_norm,Complex.normSq_eq_norm_sq]
  change ‖emb _‖ ^ 2 = _
  rw [RingHom.map_det,image hL,det_smul,norm_mul]

theorem upd (a : Fin (n+1) → G) (i : Fin (n+1)) (z : G) :
    emb ∘ Function.update a i z = Function.update (emb ∘ a) i (emb z) := by
  funext j
  by_cases e : j = i
  · subst j; rw [Function.comp_apply,Function.update_self,Function.update_self]
  · rw [Function.comp_apply,Function.update_of_ne e,Function.update_of_ne e]; rfl

theorem compare (hL : emb.mapMatrix L = (2:ℂ)^(p+54) • C)
    (a : Fin (n+1) → G) (i : Fin (n+1)) :
    weight p L (Function.update a i (-1)) ≤ weight p L (Function.update a i 1) ↔
      score C (emb ∘ a) i (-1) ≤ score C (emb ∘ a) i 1 := by
  have h : 0 < ‖((2:ℂ)^(p+54))^Fintype.card (Fin (n+1))‖ := norm_pos_iff.mpr (by norm_num)
  rw [← Int.cast_le (R:=ℝ),weight_eq hL,weight_eq hL,
    sq_le_sq₀ (by positivity) (by positivity), upd,upd,map_neg,map_one]
  unfold score
  constructor
  · intro he
    by_contra! hn
    exact not_lt.mpr he (mul_lt_mul_of_pos_left hn h)
  · exact fun he => mul_le_mul_of_nonneg_left he h.le

theorem run_eq (hL : emb.mapMatrix L = (2:ℂ)^(p+54) • C) (j : ℕ) :
    emb ∘ run p L j = rows C j := by
  induction j with
  | zero => funext i;simp [run,rows]
  | succ j ih =>
    rw [run,rows]
    split
    · simp only [upd,prefer,compare hL,ih,update,apply_ite emb,map_neg,map_one]
    · exact ih

theorem pick_eq (p : ℕ) (X Y : Mat F n) (R : M n) :
    pick p (lattice p X Y R) = select (roundMatrix p X Y R) := by
  funext i
  have h := run_eq (lattice_complex p X Y R) (n+1)
  rw [pick,select,← h,Function.comp_apply]
  have e (z : G) : emb z = 1 ↔ z = 1 := by
    constructor
    · intro a
      by_contra hn
      have r := congrArg Complex.re a
      have s := congrArg Complex.im a
      change (z:ℂ).re = _ at r
      change (z:ℂ).im = _ at s
      rw [← GaussianInt.to_real_re,Complex.one_re] at r
      rw [← GaussianInt.to_real_im,Complex.one_im] at s
      exact hn (Zsqrtd.ext (by exact_mod_cast r) (by exact_mod_cast s))
    · rintro rfl;exact map_one _
  exact decide_eq_decide.mpr (e _).symm

end SU8.IntegerSigns
