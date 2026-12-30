import SU8.ColumnCosts
import SU8.ResidualProjector

/-! Traverse the four sorted columns. The cumulative
change of basis is unitary and commutes with every diagonal
quantity constant on each eigenspace. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.OrderedBasis
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

def columns (T : M4) (c : Vec) : ℕ → M4
  | 0 => T
  | n+1 =>
    let U := columns T c n
    if h : n < 4 then U * update U c ⟨n,h⟩ else U

def shift (T : M4) (c : Vec) (n : ℕ) := Tᴴ * columns T c n
def ordered (T : M4) (c : Vec) := columns T c 4

variable {T : M4} {c : Vec}

theorem next (T : M4) (c : Vec) (k : I4) :
    columns T c (k.val+1) = columns T c k.val * update (columns T c k.val) c k := by
  rw [columns,dif_pos k.isLt]

theorem columns_unit (h : Un T) (c : Vec) (n : ℕ) : Un (columns T c n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [columns]
    split
    · exact ih.mul (update_unit ih c _)
    exact ih

theorem shift_unit (h : Un T) (c : Vec) (n : ℕ) : Un (shift T c n) :=
  h.adj.mul (columns_unit h c n)

theorem shift_eq (h : Un T) (c : Vec) (n : ℕ) :
    T*shift T c n = columns T c n := by
  rw [shift,← Matrix.mul_assoc,h.right,Matrix.one_mul]

theorem shift_comm (h : Un T) {y : Vec} (e : ∀ i j, c i = c j → y i = y j) (n : ℕ) :
    shift T c n * diagonal y = diagonal y * shift T c n := by
  unfold shift
  induction n with
  | zero => rw [columns,show Tᴴ*T=1 from h,Matrix.one_mul,Matrix.mul_one]
  | succ n ih =>
    rw [columns]
    split
    · rw [← Matrix.mul_assoc Tᴴ,Matrix.mul_assoc,update_comm e,← Matrix.mul_assoc,
        ih,Matrix.mul_assoc]
    exact ih

theorem unchanged_after (T : M4) (c : Vec) {n : ℕ} (k : I4) (h : k.val < n) (i : I4) :
    columns T c n i k = columns T c (k.val+1) i k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases t : k.val = n
    · rw [t]
    rw [columns]
    split
    · rw [keep (i:=k) (by intro u;have a := u.1;change n ≤ k.val at a;omega)]
      exact ih (by omega)
    exact ih (by omega)

theorem gram_schmidt (h : Un T) (c : Vec) (k : I4) :
    let U := columns T c k.val
    let P := projector U c k
    let j := pick U c k
    (fun r => P r j) ≠ 0 ∧ (∀ l, l < j → (fun r => P r l) = 0) ∧
    (fun r => ordered T c r k) = normed (fun r => P r j) := by
  obtain ⟨a,b,e⟩ := projected (columns_unit h c k.val) c k
  refine ⟨a,b,?_⟩
  change _ = normed (fun r => projector (columns T c k.val) c k r (pick (columns T c k.val) c k))
  rw [← e,← next]
  exact funext fun i => unchanged_after T c k k.isLt i

theorem columns_cost {x : Samples → M4} {y : Samples → Vec}
    (a : Ok live x) (b : Ok live y) (u : ∀ d, Un (x d)) (n : ℕ) :
    Ok live (fun d => columns (x d) (y d) n) := by
  induction n with
  | zero => exact a
  | succ n ih =>
    by_cases h : n < 4
    · simp only [columns,dif_pos h]
      exact ih.mul (update_cost ih b (fun d => columns_unit (u d) (y d) n) ⟨n,h⟩)
    simp only [columns,dif_neg h]
    exact ih

end SU8.OrderedBasis
