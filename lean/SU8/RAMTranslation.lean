import SU8.RAMDescent
import SU8.GeneratePlan

/-! Compilation is structural in the finite syntax, independent of public sizes and
data. Every run is simulated with logarithmic overhead per unit of generator and
sheet work. -/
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
def translate {K : Type} (key : K → Cmd) (r : Cmd) : Pattern K → Cmd
  | .empty => nil
  | .atom o n i j => primitive key o n i j
  | .cat n u v => concatenate (argCode key n) (translate key r u) (translate key r v)
  | .pipe u v => feed (translate key r u) (translate key r v)
  | .branch x y u v => decideCode key x y (translate key r u) (translate key r v)
  | .many n u => manyCode key n (translate (extend key) (suspend r) u)
  | .again x => invoke key r x
  | .outer u => translate (fun i => key (some i)) r u
  | .loop n x u v => descendCode key n x (translate (extend key) nil u)
      (translate (extend (extend key)) previous v)

theorem translates (u : Pattern K) (m : ℕ) (key : K → Cmd) (r : Cmd) :
    Translates m key r u (translate key r u) := by
  induction u generalizing m r with
  | empty => exact Translates.empty
  | atom o n i j => exact Translates.primitive _ _ _ _
  | cat n u v l t => exact (l m key r).cat n (t m key r)
  | pipe u v l t => exact (l m key r).pipe (t m key r)
  | branch x y u v l t => exact (l m key r).branch x y (t m key r)
  | many n u l => exact Translates.many _ (l (m+8) _ _)
  | again i => exact Translates.again i
  | outer u l => exact Translates.outer (l m _ r)
  | loop n x u v l t => exact Translates.loop _ _ (l (m+2) _ _) (t (m+20) _ _)

def direct (z : Pattern Unit) := translate (fun _ => src) nil z

theorem direct_exec (z : Pattern Unit) :
    ∃ H : ℕ, ∀ {Γ : List Cmd} {B D : ℕ} (n : ℕ) {a f},
      H*width B ≤ D → Stored B B a f → weight (make z n) ≤ B →
      Delivers Γ B (direct z) (.node (number n) a) (make z n) f (D*weight (make z n)) := by
  obtain ⟨H,u⟩ := translates z 1 (fun _ => src) nil
  refine ⟨H+1,?_⟩
  intro Γ B D n a f h t e
  exact u (minor h (by omega)) (unit_key n) (vacant_code (by have := major h;omega)) t e

end SU8.RAM
