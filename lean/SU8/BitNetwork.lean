import Mathlib.Data.Set.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! Deterministic bit operations with fan-in two. A wire is a
Boolean function of the entire input. Gate choice and wiring are
shared by all inputs of the declared width. Constants and fanout
require no logic gates. An execution extends its existing wires. -/
namespace SU8.BitNetwork
set_option maxHeartbeats 850000

abbrev Wire (I : Type) := I → Bool
abbrev Bank (I : Type) := Set (Wire I)

variable {I : Type}

def Has (s : Bank I) (f : Wire I) := f ∈ s ∨ ∃ a, f = fun _ => a

inductive Run : Bank I → ℕ → Bank I → Prop
  | skip (s) : Run s 0 s
  | gate {s : Bank I} {f g : Wire I} (a : Has s f) (b : Has s g) (u : Bool → Bool → Bool) :
    Run s 1 (insert (fun x => u (f x) (g x)) s)
  | seq {s t v : Bank I} {m n : ℕ} : Run s m t → Run t n v → Run s (m+n) v
  | bound {s t : Bank I} {m n : ℕ} : Run s m t → m ≤ n → Run s n t

def Bit (f : I → ℕ) (i : ℕ) : Wire I := fun x => (f x).testBit i
def Word (s : Bank I) (f : I → ℕ) := ∀ i, Has s (Bit f i)
def Block (s : Bank I) (n : ℕ) (f : I → ℕ → ℕ) :=
  ∀ i, i < n → Word s (fun x => f x i)
def Fits (n : ℕ) (f : I → ℕ) := ∀ x, f x < 2^n

variable {s t v : Bank I} {m n k : ℕ}

theorem Run.sub (h : Run s n t) : s ⊆ t := by
  induction h with
  | skip => exact Set.Subset.rfl
  | gate => exact Set.subset_insert _ _
  | seq _ _ ih jh => exact ih.trans jh
  | bound _ _ ih => exact ih

theorem Run.pad (h : Run s m t) (e : m ≤ n) : Run s n t := h.bound e

theorem Has.mono {f : Wire I} (a : Has s f) (h : Run s n t) : Has t f :=
  a.imp_left (fun e => h.sub e)

theorem Word.mono {f : I → ℕ} (a : Word s f) (h : Run s n t) : Word t f :=
  fun i => (a i).mono h

theorem Block.mono {f : I → ℕ → ℕ} (a : Block s m f) (h : Run s n t) : Block t m f :=
  fun i hi => (a i hi).mono h

theorem constant (s : Bank I) (c : Bool) : Has s (fun _ => c) := Or.inr ⟨c,rfl⟩
theorem number (s : Bank I) (c : ℕ) : Word s (fun _ => c) := fun i => constant s (c.testBit i)

theorem gate {f g : Wire I} (a : Has s f) (b : Has s g) (u : Bool → Bool → Bool) :
    ∃ t, Run s 1 t ∧ Has t (fun x => u (f x) (g x)) :=
  ⟨_,Run.gate a b u,Or.inl (Set.mem_insert _ _)⟩

theorem multiplexer {b f g : Wire I} (hb : Has s b) (hf : Has s f) (hg : Has s g) :
    ∃ t, Run s 3 t ∧ Has t (fun x => if b x then f x else g x) := by
  obtain ⟨s₁,h₁,a⟩ := gate hb hf (· && ·)
  obtain ⟨s₂,h₂,c⟩ := gate (hb.mono h₁) (hg.mono h₁) (fun v w => !v && w)
  obtain ⟨t,h₃,d⟩ := gate (a.mono h₂) c (· || ·)
  refine ⟨t,(h₁.seq h₂).seq h₃,?_⟩
  convert d using 1
  funext x
  cases b x <;> simp

theorem repeat_bank (s : Bank I) (n k : ℕ) {P : Bank I → ℕ → Prop}
    (h : P s 0) (step : ∀ t, ∀ j, j < n → Run s (j*k) t → P t j →
      ∃ u, Run t k u ∧ P u (j+1)) :
    ∃ t, Run s (n*k) t ∧ P t n := by
  induction n with
  | zero => rw [Nat.zero_mul];exact ⟨s,.skip _,h⟩
  | succ n ih =>
    obtain ⟨u,hu,a⟩ := ih (fun v j hj => step v j (by omega))
    obtain ⟨t,ht,b⟩ := step u n (by omega) hu a
    rw [Nat.succ_mul];exact ⟨t,hu.seq ht,b⟩

theorem vector (s : Bank I) (n k : ℕ) (f : I → ℕ → ℕ)
    (h : ∀ i, i < n → ∀ t, Run s (i*k) t → ∃ u, Run t k u ∧ Word u (fun x => f x i)) :
    ∃ t, Run s (n*k) t ∧ Block t n f := by
  apply repeat_bank (P:=fun t j => Block t j f)
  · intro i hi;omega
  intro t j hj e a
  obtain ⟨u,b,c⟩ := h j hj t e
  refine ⟨u,b,?_⟩
  intro i hi
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with eq|lt
  · exact eq.symm ▸ c
  · exact (a i lt).mono b

end SU8.BitNetwork
