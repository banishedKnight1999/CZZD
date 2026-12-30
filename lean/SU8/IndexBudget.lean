import SU8.LogBudget

/-! A family is indexed by public sizes and loop counters. Uniform bounds are
functions of the original input size. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
structure World where
  Input : Type
  Key : Type
  size : Input → ℕ
  env : Input → Key → ℕ
  accept : Input → ℕ → Prop
  prior : Input → ℕ → Sheet

abbrev Amount (s : World) := s.Input → ℕ
abbrev Family (s : World) := s.Input → Sheet

def Cheap (s : World) (a : Amount s) :=
  ∃ f : ℕ → ℕ, Light f ∧ ∀ i, a i ≤ f (s.size i)

variable {s : World} {a b c : Amount s} {f g : Family s}

theorem Cheap.weaken (h : Cheap s a) (e : ∀ i, b i ≤ a i) : Cheap s b := by
  obtain ⟨p,q,u⟩ := h
  exact ⟨p,q,fun i => (e i).trans (u i)⟩

theorem Cheap.lit (s : World) (m : ℕ) : Cheap s (fun _ => m) :=
  ⟨_,Light.lit m,fun _ => le_rfl⟩

theorem Cheap.digits (s : World) : Cheap s (fun i => width (s.size i)) :=
  ⟨_,Light.digits,fun _ => le_rfl⟩

theorem Cheap.add (h : Cheap s a) (k : Cheap s b) : Cheap s (fun i => a i + b i) := by
  obtain ⟨_,p,u⟩ := h
  obtain ⟨_,q,v⟩ := k
  exact ⟨_,p.add q,fun i => Nat.add_le_add (u i) (v i)⟩

theorem Cheap.mul (h : Cheap s a) (k : Cheap s b) : Cheap s (fun i => a i * b i) := by
  obtain ⟨_,p,u⟩ := h
  obtain ⟨_,q,v⟩ := k
  exact ⟨_,p.mul q,fun i => Nat.mul_le_mul (u i) (v i)⟩

theorem Cheap.width (h : Cheap s a) : Cheap s (fun i => Generator.width (a i)) :=
  (h.add (Cheap.lit s 1)).weaken fun i => Nat.add_le_add_right (Nat.log_le_self 2 (a i)) _

theorem Cheap.restrict {t : World} (h : Cheap s a) (p : t.Input → s.Input)
    (e : ∀ i, s.size (p i) = t.size i) : Cheap t (fun i => a (p i)) := by
  obtain ⟨_,u,d⟩ := h
  exact ⟨_,u,fun i => (d _).trans_eq (congrArg _ (e i))⟩

end SU8.Generator
