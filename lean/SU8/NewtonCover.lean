import SU8.NewtonCuts

/-! A finite integer list meeting every root in a prescribed grid
window. Repeated roots are covered by the recursive derivative
list without square-free factorization. -/
open Polynomial Set
noncomputable section
namespace SU8.Newton
set_option maxHeartbeats 1200000

def trials (p : ℤ[X]) (w k : ℕ) (c : List ℤ) :=
  c.flatMap (fun a => c.flatMap (fun b => variants p a b (w+1) k))

def guesses : ℕ → ℕ → ℤ[X] → List ℤ
  | _, 0, _ => []
  | w, n+1, p =>
    let c := cuts (guesses (w+1) n (derivative p)) (2^w)
    c ++ trials p w (startup (n+1)) c

def Reaches (p : ℤ[X]) (w : ℕ) (l : List ℤ) :=
  ∀ r : ℝ, |r| < 2^w → p ≠ 0 → eval r (liftZ p) = 0 → Covers l r

variable {n w : ℕ} {p : ℤ[X]}

theorem constant_root {r : ℝ} (hz : eval r (liftZ p) = 0) (hp : p ≠ 0) :
    derivative p ≠ 0 := by
  intro e
  have h := eq_C_of_derivative_eq_zero e
  rw [h,liftZ,map_C,eval_C,Int.coe_castRingHom,Int.cast_eq_zero] at hz
  exact hp (h.trans (by rw [hz,map_zero]))

theorem no_cut {a b : ℤ} {l : List ℤ} (ha : -(2^w:ℤ) ≤ a) (hb : b ≤ (2^w:ℤ))
    (hl : ∀ y ∈ Icc (a:ℝ) b, ¬ Covers l y)
    (h : Reaches p (w+1) l) (hp : p ≠ 0) : Away (liftZ p) a b := by
  intro y hy hz
  have m : -(2^w:ℝ) ≤ a := by exact_mod_cast ha
  have k : (b:ℝ) ≤ 2^w := by exact_mod_cast hb
  have he : |y| < 2^(w+1) := by
    rw [pow_succ]
    have pos : 0 < (2:ℝ)^w := by positivity
    exact abs_lt.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  exact hl _ hy (h _ he hp hz)

theorem cover (n w : ℕ) (p : ℤ[X]) (hd : p.natDegree ≤ n) :
    Reaches p w (guesses w n p) ∧ Reaches (derivative p) w (guesses w n p) := by
  induction n generalizing p w with
  | zero =>
    have h := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    have he : derivative p = 0 := by rw [h,derivative_C]
    exact ⟨fun _ _ hp hz => False.elim (constant_root hz hp he),fun _ _ hp => False.elim (hp he)⟩
  | succ n ih =>
    have d : (derivative p).natDegree ≤ n := (natDegree_derivative_le _).trans (by omega)
    obtain ⟨h₁,h₂⟩ := ih (w+1) (derivative p) d
    let l := guesses (w+1) n (derivative p)
    let c := cuts l (2^w)
    rw [guesses]
    have step (x : ℤ) (hx : x ∈ l) : x ∈ c := (cuts_mem hx _).1
    constructor
    · intro r hr hp hz
      by_cases h : Covers c r
      · exact h.mono (fun _ hx => List.mem_append_left _ hx)
      have hlt : |r| < ((2^w:ℤ):ℝ) := by exact_mod_cast hr
      obtain ⟨a,ha,b,hb,hlo,hhi,la,lb,free⟩ := enclosing hlt h
      have hw : (b:ℝ)-a ≤ 2^(w+1) := by
        have e : -(2^w:ℝ) ≤ a := by exact_mod_cast hlo
        have g : (b:ℝ) ≤ 2^w := by exact_mod_cast hhi
        rw [pow_succ];linarith
      have hm : Away (derivative (liftZ p)) a b := by
        rw [diff];exact no_cut hlo hhi free h₁ (constant_root hz hp)
      have hq : derivative (derivative (liftZ p)) = 0 ∨
          Away (derivative (derivative (liftZ p))) a b := by
        rw [diff,diff]
        by_cases e : derivative (derivative p) = 0
        · left;simp [e,liftZ]
        exact Or.inr (no_cut hlo hhi free h₂ e)
      apply (variants_spec hd la lb hz hw hm hq).mono
      intro x hx
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,hx⟩⟩)
    · intro r hr hp hz
      have ht : |r| < 2^(w+1) := hr.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
      exact (h₁ _ ht hp hz).mono (fun x hx => List.mem_append_left _ (step x hx))

end SU8.Newton
