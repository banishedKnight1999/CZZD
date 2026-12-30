import SU8.ScalarExpansion

/-! Constant, linear and product expansions. Absolute summability follows from
finite dimensionality over the reals. -/
open Filter Topology SU8.BranchSeries
noncomputable section
namespace SU8.Holomorphic
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {x y w : S} {f g u : ℂ → ℂ} {a z : ℂ} {n : ℕ}

theorem constant (a : ℂ) : Expansion (c a) (fun _ => a) := by
  exact Eventually.of_forall fun v => by
    have h := hasSum_single (f := term (c a) v) 0
      (fun n hn => by simp [term,c,PowerSeries.coeff_C,hn])
    rwa [show term (c a) v 0 = a by simp [term,c,PowerSeries.coeff_C]] at h

theorem variable_t : Expansion t (fun v => v) := by
  exact Eventually.of_forall fun v => by
    have h := hasSum_single (f := term t v) 1
      (fun n hn => by simp [term,t,PowerSeries.coeff_X,hn])
    rwa [show term t v 1 = v by simp [term,t,PowerSeries.coeff_X]] at h

theorem zero_expansion : Expansion 0 (fun _ => 0) := by simpa using constant 0

theorem one_expansion : Expansion 1 (fun _ => 1) := by simpa using constant 1

theorem Expansion.add (h : Expansion x f) (k : Expansion y g) :
    Expansion (x+y) (fun v => f v + g v) := by
  filter_upwards [h,k] with v hv kv
  exact (hv.add kv).congr_fun (fun n => by simp [term,mul_add])

theorem Expansion.neg (h : Expansion x f) : Expansion (-x) (fun v => -f v) := by
  filter_upwards [h] with v hv
  exact hv.neg.congr_fun (fun n => by simp [term])

theorem Expansion.sub (h : Expansion x f) (k : Expansion y g) :
    Expansion (x-y) (fun v => f v - g v) := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem Expansion.mul (h : Expansion x f) (k : Expansion y g) :
    Expansion (x*y) (fun v => f v * g v) := by
  filter_upwards [h,k] with v hv kv
  have hx := summable_norm_iff.mpr hv.summable
  have hy := summable_norm_iff.mpr kv.summable
  have s := summable_sum_mul_antidiagonal_of_summable_norm' hx hv.summable hy kv.summable
  rw [← hv.tsum_eq,← kv.tsum_eq,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hx hy]
  apply s.hasSum.congr_fun
  intro n
  simp only [term,PowerSeries.coeff_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [← Finset.mem_antidiagonal.mp hij,pow_add]
  ring

theorem Expansion.pow (h : Expansion x f) (n : ℕ) :
    Expansion (x^n) (fun v => (f v)^n) := by
  induction n with
  | zero => simpa using one_expansion
  | succ n ih => simpa only [pow_succ] using ih.mul h

end SU8.Holomorphic
