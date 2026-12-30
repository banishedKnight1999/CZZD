import SU8.ArchiveMachine
import SU8.TreeSheet

/-! A single finite program computes the sign, the certificate integer and all 63
signed fields. The same list of expressions is lowered at every input size. -/
open SU8.Net SU8.Board SU8.Program SU8.Wiring SU8.Encoding SU8.WireFormat
namespace SU8.UniformCompiler
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

variable {L p k n : ℕ} {P : Type} {u : P → Bool} {t : Buffer P}
abbrev Expr := Program.Tree InputKey

structure Plan where
  scale : ℕ
  pos : 1 ≤ scale
  sign : Expr
  check : Expr
  fields : Fin 63 → Expr

def column (l : Limits) : {m : ℕ} → (Fin m → Expr) → Sheet
  | 0, _ => .empty
  | _+1, f => pair (lower l layout (f 0)) (column l (fun i => f i.succ))

def Plan.sheet (c : Plan) (n : ℕ) : Sheet :=
  let l : Limits := ⟨n,c.scale⟩
  pair (lower l layout c.sign) (pair (lower l layout c.check) (column l c.fields))

def Plan.compile (c : Plan) (L p : ℕ) : Machine (Address L) := build L p (c.sheet (L+p))

def Plan.run (c : Plan) (L p : ℕ) (r : Address L → Bool) : List Bool × List Bool :=
  (c.compile L p).exec r

theorem column_get (l : Limits) (x : Bus) (f : Fin n → Expr) (j : Fin n) :
    (column l f).run x j.val = val (lower l layout (f j)) x := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [column]
    cases j using Fin.cases with
    | zero => exact pair_zero _ _ _
    | succ j => rw [Fin.val_succ,pair_next];exact ih _ _

theorem sheet_get (c : Plan) (n : ℕ) (x : Bus) :
    let l : Limits := ⟨n,c.scale⟩
    let y := (c.sheet n).run x
    y 0 = val (lower l layout c.sign) x ∧ y 1 = val (lower l layout c.check) x ∧
      ∀ j : Fin 63, y (j.val+2) = val (lower l layout (c.fields j)) x := by
  simp only [Plan.sheet]
  refine ⟨pair_zero _ _ _,?_,?_⟩
  · rw [pair_next _ _ _ 0,pair_zero]
  intro j
  rw [pair_next _ _ _ (j.val+1),pair_next _ _ _ j.val,column_get]

def Computes (c : Plan) (L p : ℕ) (R : Reply.Input) (a : Code p) (v : ℕ) :=
  let l : Limits := ⟨L+p,c.scale⟩
  let w := source L p R
  c.sign.eval l w = a.1.toNat ∧ c.check.eval l w = v ∧
    ∀ j, (c.fields j).eval l w = twos (fields a.2 j)

theorem compile_eval {R : Reply.Input} {a : Code p} {v : ℕ} {c : Plan}
    (hp : 1 ≤ p) (h : ∀ i j, PaperInput.fits L (R i j).1 ∧ PaperInput.fits L (R i j).2)
    (e : Computes c L p R a v) :
    c.run L p (ports R) = (WireFormat.write a,binary 44 v) := by
  let l : Limits := ⟨L+p,c.scale⟩
  have g : Regular l := ⟨hp.trans (Nat.le_add_left _ _),c.pos⟩
  have r := ready hp c.pos h
  have t (f : Expr) : val (lower l layout f) (registers L p R) = f.eval l (source L p R) :=
    lower_eval g _ _ _ _ r
  obtain ⟨_,_,d⟩ := emit_eval (inputs_eval L p R) (c.sheet (L+p))
  obtain ⟨i,j,k⟩ := sheet_get c (L+p) (registers L p R)
  exact finish_exec d a v (i.trans ((t _).trans e.1)) (j.trans ((t _).trans e.2.1))
    (fun m => (k m).trans ((t _).trans (e.2.2 m)))

end SU8.UniformCompiler
