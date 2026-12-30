import SU8.ControlRegisters
import SU8.GeneratePlan

/-! Executing formulas on binary registers builds the same word circuit, with a
constant factor for comparison and normalization. -/
open SU8.Generator
namespace SU8.IndexBits
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {a b d t : Digits} {k n x y : ℕ} {i j : Bool}
variable {K : Type}

theorem render_refines (p : Pattern K) (r : K → ℕ) (s : K → Digits) (h : Env r s)
    (a b : ℕ → Built) (v : ∀ j, Refines (a j) (b j)) :
    Refines (render s a p) (p.run r b) := by
  induction p generalizing a b with
  | empty => exact Refines.refl _
  | atom o n i j =>
    have := h.price n
    have := h.price i
    have := h.price j
    simp only [Refines,render,Pattern.run,h.read,true_and]
    omega
  | cat n _ _ x y =>
    rw [render,Pattern.run,h.read]
    have := h.price n
    exact (x r s h a b v).cat (y r s h a b v) _ (by omega)
  | pipe _ _ x y => exact (x _ _ h _ _ v).pipe (y _ _ h _ _ v)
  | branch i j _ _ x y =>
    obtain ⟨e,d⟩ := h.test i j
    simp only [render,Pattern.run,e]
    split
    · exact (x _ _ h _ _ v).extra d
    exact (y _ _ h _ _ v).extra d
  | many n _ x =>
    rw [render,Pattern.run,h.read]
    have := h.price n
    exact (batch_refines (fun j => x _ _ (h.bind j) _ _ v) _ _).extra (by omega)
  | again i =>
    rw [render,Pattern.run,h.read]
    have := h.price i
    exact (v _).extra (by omega)
  | outer _ x =>
    exact (x (fun i => r (some i)) (fun i => s (some i)) (fun i => h (some i)) _ _ v).extra
      (by decide)
  | loop n i _ _ x y =>
    rw [render,Pattern.run,h.read,h.read]
    have := h.price n
    have := h.price i
    exact (descend_refines (fun k => x _ _ (h.bind k) vacant vacant (fun _ => Refines.refl _))
      (fun j k u w t => y _ _ ((h.bind k).bind j) u w t) _ _).extra (by omega)

def generate (p : Pattern Unit) (n : ℕ) := render (fun _ => code n) vacant p

theorem generate_refines (p : Pattern Unit) (n : ℕ) :
    Refines (generate p n) (make p n) :=
  render_refines _ _ _ (fun _ => code_spec _) _ _ (fun _ => Refines.refl _)

def passes (g : GeneratorPair) (L p : ℕ) :=
  Built.pipe (generate g.read (L+p)) (generate g.core p)

end SU8.IndexBits
