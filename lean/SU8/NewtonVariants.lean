import SU8.NewtonSolver
import SU8.NewtonPieces

/-! Four sign and orientation choices cover an interval with
no derivative zero and no change of curvature. -/
open Polynomial Set
noncomputable section
namespace SU8.Newton
set_option maxHeartbeats 1000000

def pair (p : ℤ[X]) (a b : ℤ) (w k : ℕ) : List ℤ :=
  [refinePiece p a b w k,-refinePiece (flip p) (-b) (-a) w k]

def variants (p : ℤ[X]) (a b : ℤ) (w k : ℕ) :=
  pair p a b w k ++ pair (-p) a b w k

def Covers (l : List ℤ) (r : ℝ) := ∃ x ∈ l, |(x:ℝ)-r| ≤ 2

variable {n w : ℕ} {p : ℤ[X]} {a b : ℤ} {r : ℝ}

theorem Covers.mono {l m : List ℤ} (h : Covers l r) (e : ∀ x ∈ l, x ∈ m) :
    Covers m r := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨x,e _ hx,he⟩

theorem pair_spec (hd : p.natDegree ≤ n) (ha : (a:ℝ) < r) (hb : r < b)
    (hz : eval r (liftZ p) = 0) (hw : (b:ℝ)-a ≤ 2^w)
    (hp : ∀ x ∈ Icc (a:ℝ) b, 0 < eval x (derivative (liftZ p)))
    (hq : derivative (derivative (liftZ p)) = 0 ∨
      Away (derivative (derivative (liftZ p))) a b) :
    Covers (pair p a b w (startup n)) r := by
  rcases curvature hq with h|h
  · exact ⟨_,List.mem_cons_self,solver (piece_of_convex ha hb.le hz hp h) hd hw⟩
  · have e := reflected ha.le hb hz hp h
    rw [← Int.cast_neg,← Int.cast_neg] at e
    have hd' : (flip p).natDegree ≤ n := (flip_degree _).le.trans hd
    have hw' : ((-a:ℤ):ℝ)-((-b:ℤ):ℝ) ≤ 2^w := by rw [Int.cast_neg,Int.cast_neg];linarith
    have t := solver e hd' hw'
    refine ⟨-refinePiece (flip p) (-b) (-a) w (startup n),by simp [pair],?_⟩
    rw [Int.cast_neg,← abs_neg,neg_sub,sub_neg_eq_add,add_comm]
    rwa [sub_neg_eq_add] at t

theorem variants_spec (hd : p.natDegree ≤ n) (ha : (a:ℝ) < r) (hb : r < b)
    (hz : eval r (liftZ p) = 0) (hw : (b:ℝ)-a ≤ 2^w)
    (hp : Away (derivative (liftZ p)) a b)
    (hq : derivative (derivative (liftZ p)) = 0 ∨
      Away (derivative (derivative (liftZ p))) a b) :
    Covers (variants p a b w (startup n)) r := by
  rcases hp.sign with h|h
  · exact (pair_spec hd ha hb hz hw h hq).mono (fun _ hx => List.mem_append_left _ hx)
  · have e : liftZ (-p) = -liftZ p := by simp [liftZ]
    have hm : p.natDegree = (-p).natDegree := (natDegree_neg p).symm
    apply Covers.mono (pair_spec (hm.ge.trans hd) ha hb _ hw _ _)
    · exact fun _ hx => List.mem_append_right _ hx
    · rw [e,eval_neg,hz,neg_zero]
    · intro x hx
      rw [e,derivative_neg,eval_neg]
      exact neg_pos.mpr (h _ hx)
    · rw [e,derivative_neg,derivative_neg]
      rcases hq with u|u
      · left;rw [u,neg_zero]
      · right;intro x hx;rw [eval_neg];exact neg_ne_zero.mpr (u _ hx)

end SU8.Newton
