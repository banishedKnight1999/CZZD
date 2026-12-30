import SU8.DataDispatch

/-! Translation invariant. Execution carries the current context, a data bus and a
lexically bound previous level. The time multiplier is independent of the recursion
depth. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.Generator
variable {s t : List Data} {w v : Word} {i o : Bool} {x y : ℕ}

open Board (Bus UnitOp Sheet cut)
open Serial (bits bits_length)
variable {f g : Bus} {B L N : ℕ}

variable {K : Type} {key : K → Cmd} {env : K → ℕ} {u v : Pattern K}
variable {D H : ℕ} {prev : ℕ → Built} {z : Built} {ctx : Data}
def weight (z : Built) := z.output.fee + z.time

theorem weight_extra (z : Built) (n : ℕ) :
    weight (z.extra n) = weight z + n := by simp [weight,Built.extra,add_assoc]

theorem weight_cat (z w : Built) (n k : ℕ) :
    weight (Built.cat n z w k) = weight z + weight w + max 1 n + k := by
  simp only [weight,Built.cat,Sheet.fee]
  omega

theorem weight_pipe (z w : Built) :
    weight (Built.pipe z w) = weight z + weight w + 2 := by
  simp only [weight,Built.pipe,Sheet.fee]
  omega

theorem out_bound (e : weight z ≤ B) : z.output.fee ≤ B := (Nat.le_add_right _ _).trans e

def Delivers (Γ : List Cmd) (B : ℕ) (p : Cmd) (a : Data) (z : Built) (f : Bus) (t : ℕ) :=
  ∃ b, Exec Γ p a b t ∧ Stored B z.output.fee b (z.output.run f)

theorem Delivers.pad (e : Delivers Γ B p a z f n) (h : n ≤ k) :
    Delivers Γ B p a z f k := by
  obtain ⟨b,t,hb⟩ := e
  exact ⟨b,t.pad h,hb⟩

theorem Delivers.seq (x : Exec Γ p a b n) (e : Delivers Γ B q b z f k) :
    Delivers Γ B (.seq p q) a z f (n+k+1) := by
  obtain ⟨c,t,hc⟩ := e
  exact ⟨c,x.seq t,hc⟩

def Repeatable (Γ : List Cmd) (B D m : ℕ) (r : Cmd) (ctx : Data) (prev : ℕ → Built) :=
  ∀ x {a f}, Stored B B a f → weight (prev x) ≤ B →
    Delivers Γ B r (.node ctx (.node (number x) a)) (prev x) f (D*weight (prev x)+m)

theorem vacant_code (h : 1 ≤ D) : Repeatable Γ B D m nil ctx vacant := by
  intro x a f _ _
  refine ⟨_,Exec.nil.pad ?_,Stored.empty⟩
  simp only [weight,vacant,Sheet.fee,zero_add,mul_one]
  omega

def Translates (m : ℕ) (key : K → Cmd) (r : Cmd) (u : Pattern K) (p : Cmd) :=
  ∃ H : ℕ, ∀ {Γ : List Cmd} {B D : ℕ} {env : K → ℕ} {prev : ℕ → Built} {ctx a : Data} {f : Bus},
    H * width B ≤ D → Valid key m env ctx → Repeatable Γ B D m r ctx prev →
    Stored B B a f → weight (u.run env prev) ≤ B →
    Delivers Γ B p (.node ctx a) (u.run env prev) f (D*weight (u.run env prev))

theorem major (h : H*width B ≤ D) : H ≤ D :=
  (Nat.le_mul_of_pos_right _ (width_pos B)).trans h

theorem minor (h : H*width B ≤ D) (e : k ≤ H) : k*width B ≤ D :=
  (Nat.mul_le_mul_right _ e).trans h

theorem Valid.relax (e : Valid key m env a) (h : m ≤ k) : Valid key k env a :=
  fun Γ i => (e Γ i).pad h

theorem Valid.argument (h : Valid key m env ctx) (i : Ix K) :
    Exec Γ (seq left (RAM.expression key i)) (.node ctx a) (number (i.eval env))
      ((m+64)*i.cost env+2) := (h.expression i).toLeft

theorem Translates.empty : Translates m key r .empty nil := by
  refine ⟨1,?_⟩
  intro Γ B D env prev ctx a f h _ _ _ _
  refine ⟨_,Exec.nil.pad ?_,Stored.empty⟩
  simp only [Pattern.run,weight,Sheet.fee,zero_add,mul_one]
  exact major h

end SU8.RAM
