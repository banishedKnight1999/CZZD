import SU8.EndpointPolynomial
import SU8.RealColumns

/-! The leading coefficient at z infinity is the determinant for
the coordinate output. A projective input at infinity is excluded
by the same cubic-leading-coefficient test as in sign recovery. -/
open Polynomial SU8.Elimination SU8.PaperTests SU8.RealColumns SU8.ExactTables
open SU8.ComplexTables SU8.ReducedTransfer SU8.Compiler
noncomputable section
namespace SU8.EndpointPolynomial
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

variable {d e k m : ℕ} {f g : Coeff}

theorem stretch_det (hf : ResultantDegree.weighted d k 1 f)
    (hg : ResultantDegree.weighted e m 1 g) :
    (syl d e (stretchRows k f) (stretchRows m g)).det =
      stretch (k*e+(m+e)*d) (syl d e f g).det := by
  apply mul_left_cancel₀ (X_ne_zero : (X:ℝ[X]) ≠ 0)
  apply Polynomial.funext
  intro t
  rw [eval_mul,eval_X,eval_mul,eval_X]
  by_cases h : t = 0
  · rw [h,zero_mul,zero_mul]
  have hd : (syl d e f g).det.natDegree ≤ k*e+(m+e)*d := by
    apply (ResultantDegree.projection_degree (Or.inr rfl) hf hg).trans
    rw [one_mul,mul_comm e k,mul_comm d]
  rw [stretch_at hd h,specialize_det,specialize_det]
  have hc := change_variable d e (a:=t^k) (b:=t^m) (f:=specialize f (chart t))
    (g:=specialize g (chart t)) (f':=specialize (stretchRows k f) t)
    (g':=specialize (stretchRows m g) t) h
    (fun _ hi => rows_at hf h hi) (fun _ hi => rows_at hg h hi)
  rw [hc,← pow_add,← pow_mul,← pow_mul,← pow_add]

theorem endpoint_det (hf : ResultantDegree.weighted d k 1 f)
    (hg : ResultantDegree.weighted e m 1 g)
    (hd : (syl d e f g).det.natDegree = k*e+(m+e)*d)
    (hn : (syl d e f g).det ≠ 0) :
    (syl d e (specialize (stretchRows k f) 0) (specialize (stretchRows m g) 0)).det ≠ 0 := by
  rw [← specialize_det,stretch_det hf hg,stretch_zero,← hd]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hn) (pow_ne_zero _ (by norm_num))

theorem pull_root (hf : ResultantDegree.weighted d k 1 f)
    (hg : ResultantDegree.weighted e m 1 g) (hd : 0 < d) (he : 0 < e)
    {t : ℝ} (ht : t ≠ 0) (z : Option ℝ)
    (a : atLine d (specialize (stretchRows k f) t) z = 0)
    (b : atLine e (specialize (stretchRows m g) t) z = 0) :
    eval (chart t) (syl d e f g).det = 0 := by
  have h := common_root hd he z a b
  rw [change_variable d e (a:=t^k) (b:=t^m) (f:=specialize f (chart t))
    (g:=specialize g (chart t)) ht (fun _ hi => rows_at hf ht hi)
      (fun _ hi => rows_at hg ht hi)] at h
  rw [specialize_det]
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

attribute [local irreducible] syl equations stretchRows

variable {v : ExactTables.Vector} {U : Proxy.M 7} {D t : ℝ}

theorem nonzero (h : Line v) (hn : Normal v U D) :
    (syl 3 72 (specialize (stretchRows 3 (equations v).b) 0)
      (specialize (stretchRows 66 (PaperTests.g (equations v))) 0)).det ≠ 0 := by
  have o := h.agrees.orders (h.branches hn)
  have e := h.coherent.numerator
  rw [map_one,one_mul] at e
  have f := real_factors (h.agrees.factors o)
  have hd := f.degP
  have hp := (Algorithm.nonzero f).1
  change (tables v).real.P.natDegree = 630 at hd
  change (tables v).real.P ≠ 0 at hp
  rw [e] at hd hp
  exact endpoint_det (cubic_weight v) (marker_weight v) hd hp

theorem finite_input (h : Line v) (hn : Normal v U D) (ht : t ≠ 0)
    (z : Option ℝ)
    (hb : atLine 3 (specialize (stretchRows 3 (equations v).b) t) z = 0)
    (hg : atLine 72 (specialize (stretchRows 66 (PaperTests.g (equations v))) t) z = 0) :
    z ≠ none := by
  have he : eval (chart t) (PaperTests.raw (equations v)) = 0 :=
    pull_root (cubic_weight v) (marker_weight v) (by decide) (by decide) ht z hb hg
  have hp : eval (chart t) (tables v).real.P = 0 := by
    rw [h.coherent.numerator,eval_mul,he,mul_zero]
  have o := h.agrees.orders (h.branches hn)
  have hz := (h.agrees.roots o).mpr ⟨hp,avoids h.agrees (orientation h hn) _⟩
  have hl := leading_ne h.agrees o hz h.coherent.leading
  rintro rfl
  rw [atLine,rows_at (cubic_weight v) ht le_rfl] at hb
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ ht)) hl hb

end SU8.EndpointPolynomial
