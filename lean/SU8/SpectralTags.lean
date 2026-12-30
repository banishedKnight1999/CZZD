import SU8.OrderedColumns

/-! Equal ordered eigenvalue lists do not depend on
a choice of eigenvectors. A nonzero determinant gives a matching
permutation even at repeated eigenvalues. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.OrderedBasis
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

def Shows (H : M4) (c : Vec) (T : M4) := Un T ∧ H*T = T*diagonal c

variable {H T U : M4} {c d : Vec}

theorem Shows.test {J : Type} {F : Domain J} {a b : J → M4} {x : J → Vec}
    (h : Ok F a) (v : Ok F x) (t : Ok F b) : Test F (fun j => Shows (a j) (x j) (b j)) :=
  t.isUnitary.and ((h.mul t).eq (t.mul v.diag))

theorem Shows.eq (h : Shows H c T) : H = T*diagonal c*Tᴴ := by
  rw [← h.2,Matrix.mul_assoc,h.1.right,Matrix.mul_one]

theorem Shows.of_eq (h : Un T) (e : H = T*diagonal c*Tᴴ) : Shows H c T := by
  refine ⟨h,?_⟩
  rw [e,Matrix.mul_assoc _ Tᴴ,show Tᴴ*T = 1 from h,Matrix.mul_one]

theorem Shows.columns (h : Shows H c T) (n : ℕ) : Shows H c (OrderedBasis.columns T c n) := by
  refine ⟨columns_unit h.1 c n,?_⟩
  rw [← shift_eq h.1,← Matrix.mul_assoc,h.2,Matrix.mul_assoc,
    ← shift_comm h.1 (c:=c) (fun _ _ e => e),Matrix.mul_assoc]

theorem Shows.overlap (h : Shows H c T) (u : Shows H d U) (i j : I4)
    (b : (Tᴴ*U) i j ≠ 0) : c i = d j := by
  have a : diagonal c * (Tᴴ*U) = (Tᴴ*U)*diagonal d := by
    have w : Tᴴ*H = diagonal c * Tᴴ := by
      rw [h.eq,← Matrix.mul_assoc,← Matrix.mul_assoc,show Tᴴ*T=1 from h.1,Matrix.one_mul]
    rw [← Matrix.mul_assoc,← w,Matrix.mul_assoc,u.2,Matrix.mul_assoc]
  have v := congrArg (fun x : M4 => x i j) a
  simpa only [diagonal_mul,mul_diagonal,mul_comm _ (d j),mul_left_inj' b] using v

theorem matched (h : Un T) :
    ∃ σ : Equiv.Perm I4, ∀ j, T (σ j) j ≠ 0 := by
  have t : T.det ≠ 0 := norm_ne_zero_iff.mp ((ExteriorPhase.unit_det h).trans_ne one_ne_zero)
  rw [det_apply'] at t
  obtain ⟨s,_,g⟩ := Finset.exists_ne_zero_of_sum_ne_zero t
  refine ⟨s,fun j hj => ?_⟩
  exact g (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) hj))

theorem Shows.matching (h : Shows H c T) (u : Shows H d U) :
    ∃ σ : Equiv.Perm I4, c ∘ σ = d := by
  obtain ⟨s,g⟩ := matched (h.1.adj.mul u.1)
  exact ⟨s,funext fun j => h.overlap u _ _ (g j)⟩

theorem Shows.sorted {α : Type} [PartialOrder α] (key : ℂ → α)
    (hc : Monotone (key ∘ c)) (hd : Monotone (key ∘ d))
    (h : Shows H c T) (u : Shows H d U) : key ∘ c = key ∘ d := by
  obtain ⟨s,g⟩ := h.matching u
  subst d
  exact Tuple.unique_monotone (f:=key ∘ c) (σ:=Equiv.refl _) (τ:=s) hc hd

end SU8.OrderedBasis
