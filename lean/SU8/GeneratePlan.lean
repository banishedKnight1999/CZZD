import SU8.GenerateTree
import SU8.TwoPassClock

/-! At each pass the only argument of the generator is its public size. The same
finite expression produces all word instructions and row offsets. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
open SU8.UniformCompiler SU8.BitCost
open SU8.BitNetwork (Quasi)
variable {L p k : ℕ}
def sizes : World where
  Input := ℕ
  Key := Unit
  size n := n
  env n _ := n
  accept _ _ := False
  prior _ _ := .empty

theorem closed : Closed sizes := fun _ _ h => h

theorem input : Num sizes (fun i => i) := Num.read (s:=sizes) () (Cheap.digits sizes)

theorem column_gen (f : Fin n → Expr) :
    Gen sizes (fun i => column ⟨i,k⟩ f) := by
  induction n with
  | zero => exact Gen.empty sizes
  | succ n ih =>
    exact (Gen.lower closed input k layout (f 0)).pair (ih (fun i => f i.succ))

theorem loader_gen (b : Loader) : Gen sizes b.sheet := column_gen b.operations

theorem plan_gen (c : Plan) : Gen sizes c.sheet :=
  (Gen.lower closed input c.scale layout c.sign).pair
    ((Gen.lower closed input c.scale layout c.check).pair (column_gen c.fields))

def make (p : Pattern Unit) (n : ℕ) := p.run (fun _ => n) vacant

def Generates (f : ℕ → Sheet) (p : Pattern Unit) :=
  (∀ n, (make p n).output = f n) ∧ Quasi (fun n => (make p n).time)

theorem uniform {f : ℕ → Sheet} (v : Gen sizes f) (u : Quasi (fun n => (f n).fee)) :
    ∃ p, Generates f p := by
  obtain ⟨p,A,h,r⟩ := v
  have e (n : ℕ) : Covers (A n) (f n) (make p n) := by
    have t := r n 0 vacant (fun _ a => False.elim a)
    rw [zero_add] at t
    exact t
  exact ⟨p,fun n => (e n).1,
    (h.quasi (u.add (Quasi.constant 1))).weaken fun n _ => (e n).2⟩

structure GeneratorPair where
  read : Pattern Unit
  core : Pattern Unit

def Makes (c : TwoPass) (g : GeneratorPair) :=
  Generates c.reader.sheet g.read ∧ Generates c.core.sheet g.core

theorem makes (c : TwoPass) : ∃ g, Makes c g := by
  obtain ⟨a,h⟩ := uniform (loader_gen c.reader) c.reader.quasi
  obtain ⟨b,d⟩ := uniform (plan_gen c.core) c.core.sheet_quasi
  exact ⟨⟨a,b⟩,h,d⟩

end SU8.Generator
