import SU8.GridLoader

/-! Compile the input conversion at size L+p, then synthesize, encode and check at
size p. No instruction in the second sheet can read the input matrix. -/
open SU8.Net SU8.Board SU8.Program SU8.Wiring SU8.Circuit SU8.Reply
namespace SU8.UniformCompiler
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {L p k n : ℕ}
open SU8.Encoding SU8.WireFormat

structure TwoPass where
  reader : Loader
  core : Plan
  width : 47 ≤ core.scale

def TwoPass.sheet (c : TwoPass) (L p : ℕ) :=
  Sheet.pipe (c.reader.sheet (L+p)) (c.core.sheet p)

def TwoPass.compile (c : TwoPass) (L p : ℕ) : Machine (Address L) :=
  build L p (c.sheet L p)

def TwoPass.run (c : TwoPass) (L p : ℕ) (v : Address L → Bool) : List Bool × List Bool :=
  (c.compile L p).exec v

def CoreOutput (c : Plan) (p : ℕ) (R : Input) (a : Code p) (v : ℕ) :=
  let l : Limits := ⟨p,c.scale⟩
  let w := kept p R
  c.sign.eval l w = a.1.toNat ∧ c.check.eval l w = v ∧
    ∀ j, (c.fields j).eval l w = twos (fields a.2 j)

theorem two_pass_eval {c : TwoPass} {i : Sizes} {x : Sample i} {a : Code i.2.val} {v : ℕ}
    (b : Rounds c.reader) (e : CoreOutput c.core i.2.val x.val a v) :
    c.run i.1 i.2.val (ports x.val) = (WireFormat.write a,binary 44 v) := by
  let l : Limits := ⟨i.2.val,c.core.scale⟩
  let y := (c.reader.sheet (i.1+i.2.val)).run (registers i.1 i.2.val x.val)
  have g : Regular l := ⟨i.2.property,c.core.pos⟩
  have r := b.ready i x c.width
  have t (f : Expr) : val (lower l layout f) y = f.eval l (kept i.2.val x.val) :=
    lower_eval g _ _ _ _ r
  obtain ⟨_,_,d⟩ := emit_eval (inputs_eval i.1 i.2.val x.val) (c.sheet i.1 i.2.val)
  have u : (c.sheet i.1 i.2.val).run (registers i.1 i.2.val x.val) =
      (c.core.sheet i.2.val).run y := by rw [TwoPass.sheet,Sheet.run]
  rw [u] at d
  obtain ⟨i₀,i₁,j⟩ := sheet_get c.core i.2.val y
  exact finish_exec d a v (i₀.trans ((t _).trans e.1)) (i₁.trans ((t _).trans e.2.1))
    (fun m => (j m).trans ((t _).trans (e.2.2 m)))

end SU8.UniformCompiler
