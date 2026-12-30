import SU8.TreeIndices
import SU8.SheetGrammar

/-! Index expressions compile to a finite program. A lexical environment stores bit
strings, and extension increases the cost of access by two instructions. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.IndexBits
variable {s t w v : Word} {i o : Bool}

open SU8.Generator
variable {K : Type} {key : K → Cmd} {env : K → ℕ}

def Valid (key : K → Cmd) (m : ℕ) (env : K → ℕ) (a : Data) :=
  ∀ Γ j, Exec Γ (key j) a (number (env j)) m

def extend (key : K → Cmd) : Option K → Cmd
  | none => left
  | some j => seq right (key j)

theorem Valid.extend (h : Valid key m env a) (x : ℕ) :
    Valid (RAM.extend key) (m+2) (push env x) (.node (number x) a) := by
  rintro Γ (_|j)
  · exact Exec.fst.pad (show 1 ≤ m+2 by omega)
  exact (h Γ j).toRight

theorem unit_key (n : ℕ) : Valid (fun _ : Unit => src) 1 (fun _ => n) (number n) :=
  fun _ _ => .src

def expression (key : K → Cmd) : Ix K → Cmd
  | .reg i => key i
  | .lit v => literal (code v)
  | .bin op x y => seq (pair (expression key x) (expression key y)) (operate op)

theorem charge_pos (op : Arith) (x y : ℕ) : 0 < op.cost x y := by
  cases op <;> simp only [Arith.cost,volume] <;> positivity

theorem Valid.expression (h : Valid key m env a) (v : Ix K) :
    Exec Γ (RAM.expression key v) a (number (v.eval env)) ((m+64)*v.cost env) := by
  induction v with
  | lit x =>
    rw [RAM.expression,Ix.cost,Ix.eval]
    exact (number_lit x).pad (by rw [add_mul];omega)
  | reg i =>
    rw [RAM.expression,Ix.cost,Ix.eval]
    exact (h Γ i).pad (by rw [mul_add,mul_one];omega)
  | bin op x y l r =>
    rw [RAM.expression,Ix.cost,Ix.eval,mul_add,mul_add]
    refine ((l.pair r).seq (compute op _ _)).pad ?_
    have := charge_pos op (x.eval env) (y.eval env)
    have := Nat.mul_le_mul_right (op.cost (x.eval env) (y.eval env))
      (show 64 ≤ m+64 by omega)
    omega

theorem compare_exec (x y : ℕ) :
    Exec Γ (seq minus right) (numbers x y) (RAM.digit (decide (x < y)))
      (144*(max (width x) (width y)+1)+2) := (sub_num x y).second

def precedes (key : K → Cmd) (x y : Ix K) :=
  seq (pair (expression key x) (expression key y)) (seq minus right)

theorem Valid.precedes (h : Valid key m env a) (x y : Ix K) :
    Exec Γ (RAM.precedes key x y) a (RAM.digit (decide (x.eval env < y.eval env)))
      ((m+256)*(x.cost env+y.cost env+1)) := by
  refine (((h.expression x).pair (h.expression y)).seq (compare_exec _ _)).pad ?_
  have := x.output env
  have := y.output env
  simp only [add_mul,mul_add,mul_one]
  omega

end SU8.RAM
