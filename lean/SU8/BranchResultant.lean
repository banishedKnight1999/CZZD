import SU8.FixedProxy

/-! Resultants along a single root branch. The second polynomial
can lose degree at the base point. The adjugate gives divisibility
over the full coefficient ring without factoring the other branches. -/
open Matrix Polynomial SU8.Elimination SU8.FixedProxy
noncomputable section
namespace SU8.BranchResultant
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

variable {R T : Type} [CommRing R] [CommRing T] {d e : ℕ}

def proj (d e : ℕ) (b g : R[X]) := (syl d e b.coeff g.coeff).det

theorem proj_map (φ : R →+* T) (d e : ℕ) (b g : R[X]) :
    φ (proj d e b g) = proj d e (b.map φ) (g.map φ) := by
  have eq (p : R[X]) : φ ∘ p.coeff = (p.map φ).coeff := by
    funext i;rw [coeff_map];rfl
  rw [proj,proj,FixedProxy.map_syl,eq,eq]

theorem column {p : R[X]} (hp : p.natDegree ≤ d) (x : R) {n i : ℕ} (hi : i+d<n) :
    ∑ j : Fin n, row d p.coeff i j.val * x^j.val = eval x p * x^i := by
  rw [row_sum hi,atLine,eval_eq_sum_range' (Nat.lt_succ_of_le hp)]

theorem evaluation_dvd {b g : R[X]} (hd : 0 < d) (hb : b.natDegree ≤ d)
    (hg : g.natDegree ≤ e) {x : R} (h : eval x b = 0) :
    eval x g ∣ proj d e b g := by
  let M := syl d e b.coeff g.coeff
  let v : Fin (e+d) → R := fun i => x^i.val
  have part (i : Fin (e+d)) : eval x g ∣ (M *ᵥ v) i := by
    change eval x g ∣ ∑ j, M i j * x^j.val
    by_cases hi : i.val < e
    · simp only [M,syl,of_apply,hi,if_true]
      rw [column hb x (by omega),h,zero_mul]
      exact dvd_zero _
    · simp only [M,syl,of_apply,hi,if_false]
      rw [column hg x (by omega)]
      exact dvd_mul_right _ _
  let j : Fin (e+d) := ⟨0,by omega⟩
  have rowD : eval x g ∣ (M.adjugate *ᵥ (M *ᵥ v)) j := by
    change eval x g ∣ ∑ i, M.adjugate j i * (M *ᵥ v) i
    exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (part i) _)
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec_assoc,one_mulVec,Pi.smul_apply,
    smul_eq_mul,show v j = 1 from pow_zero x,mul_one] at rowD
  exact rowD

theorem exists_root {b g : ℂ[X]} (hd : 0 < d) (hb : b.natDegree = d)
    (hg : g.natDegree ≤ e) (h : proj d e b g = 0) :
    ∃ x : ℂ, eval x b = 0 ∧ eval x g = 0 := by
  by_contra! absent
  have cp : IsCoprime b g := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro x
    change eval x b ≠ 0 ∨ eval x g ≠ 0
    exact or_iff_not_imp_left.mpr (by simpa only [not_not] using absent x)
  obtain ⟨v,vn,vz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  let a := fun i : Fin e => v (i.castAdd d)
  let r := fun i : Fin d => v (i.natAdd e)
  have eq : pack a*b + pack r*g = 0 := syl_annihilator hb.le hg v vz
  have m : b ∣ pack r := cp.dvd_of_dvd_mul_right (by
    rw [eq_neg_of_add_eq_zero_right eq];exact dvd_neg.mpr (dvd_mul_left _ _))
  have w : pack r = 0 := by
    apply Classical.byContradiction
    intro hn
    have hr := natDegree_le_of_dvd m hn
    rw [hb] at hr
    exact (not_lt.mpr hr) (pack_lt hn)
  have nz : b ≠ 0 := by intro z;rw [z,natDegree_zero] at hb;omega
  rw [w,zero_mul,add_zero] at eq
  have z := (mul_eq_zero.mp eq).resolve_right nz
  apply vn;funext i
  exact Fin.addCases (fun j => congrFun (pack_zero z) j) (fun j => congrFun (pack_zero w) j) i

end SU8.BranchResultant
