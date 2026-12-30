import SU8.FourthForm
import SU8.FourthTable

/-! Evaluate the quartic projection by interpolation at 13 nodes.
Both the input and output interpolation ranges include their top
coefficient, irrespective of the degree after specialization. -/
open Polynomial SU8.Residue SU8.AnchorK SU8.Elimination SU8.TransferK
open SU8.FixedProxy SU8.PolarPolynomial
noncomputable section
namespace SU8.FourthTable
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

theorem actual (T : Mat 5) (B : Mat 8)
    (ht : ∀ i j : Fin 5,
      (AnchorK.block B (i.val:K) (j.val:K)).det = peval T (i.val:K) (j.val:K)) :
    finiteGrid (raw B) = T := by
  have h (x : Fin 5) :
      (fun i : Fin 5 => ∑ j, finiteGrid (raw B) i j * (x.val:K)^j.val) =
      (fun i : Fin 5 => ∑ j, T i j * (x.val:K)^j.val) := by
    apply quartic_unique
    intro y
    have hh := ht x y
    rw [TransferK.sample,← peval_eq,peval_sum,peval_sum] at hh
    simpa only [mul_comm] using hh
  ext i j
  exact congrFun (quartic_unique (a:=finiteGrid (raw B) i) (b:=T i)
    (fun x => congrFun (h x) i)) j

theorem entry (T : Mat 5) (B : Mat 8)
    (ht : finiteGrid (raw B) = T) (z : K) (j : ℕ) (hj : j < 5) :
    (evalRingHom z ∘ FourthForm.sumForm (raw B)) j = terms T z true j ∧
    (evalRingHom z ∘ FourthForm.diffForm (raw B)) j = terms T z false j := by
  subst T
  simp only [terms,dif_pos hj,sd,Bool.false_eq_true,if_false,if_true,finiteGrid,Matrix.of_apply,
    Function.comp_apply,coe_evalRingHom,FourthForm.sumForm,FourthForm.diffForm,
    Polynomial.eval_mul,Polynomial.eval_add,eval_C,Polynomial.eval_pow,eval_X]
  change _ = (raw B 0 j + raw B 4 j) * (z^2+2) + (raw B 3 j - raw B 1 j) * z +
    2 * raw B 2 j ∧ _ = (raw B 4 j - raw B 0 j) * z + raw B 1 j + raw B 3 j
  constructor <;> ring

theorem row_eq {a b : ℕ → K} (s j : ℕ) (e : ∀ k < 5, a k = b k) :
    row 4 a s j = row 4 b s j := by
  unfold row
  split
  · exact e _ (by omega)
  · rfl

theorem eval_grid (T : Mat 5) (B : Mat 8)
    (ht : finiteGrid (raw B) = T) (z : K) :
    (FourthForm.resultant B).eval z = 505^4 * (grid T z).det := by
  rw [FourthForm.resultant,Polynomial.eval_mul,eval_C,half]
  refine congrArg (fun v : K => (505:K)^4 * v) ?_
  unfold SourceForms.det
  rw [← coe_evalRingHom,FixedProxy.map_syl]
  apply congrArg Matrix.det
  ext i j
  simp only [grid,syl,Matrix.of_apply]
  split
  · exact row_eq _ _ (fun k hk => (entry T B ht z k hk).1)
  · exact row_eq _ _ (fun k hk => (entry T B ht z k hk).2)

theorem interpolate (T : Mat 5) (B : Mat 8) (p : K[X])
    (ht : finiteGrid (raw B) = T) (hp : p.natDegree = 12)
    (hg : ∀ i : Fin 13, (grid T (i.val:K)).det = 16 * p.eval (i.val:K)) :
    FourthForm.resultant B = p := by
  apply grid_unique (n:=13) (by decide) _ _ (Nat.lt_succ_of_le (FourthForm.degree _)) (by omega)
  intro i
  rw [eval_grid _ _ ht,hg,← mul_assoc,show (505:K)^4*16=1 by decide,one_mul]

end SU8.FourthTable
