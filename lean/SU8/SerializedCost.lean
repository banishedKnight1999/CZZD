import SU8.EmitWires

/-! Combine the costs of all fields in one network. The leading
digits of the public precision need no gates. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.OutputCost
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open SU8.CompilerRun SU8.Emission SU8.Encoding SU8.PhysicalAudit
open SU8.Rounding hiding digits
open SU8.Budget SU8.Reconstruct
open scoped Classical
variable {m n : ℕ}
open SU8.WireFormat SU8.BitNetwork

def unionBanks {S : Stage} (f : Fin n → Banks S) : Banks S :=
  fun i => {u | ∃ j, u ∈ f j i}

theorem collect {S : Stage} {f : Fin n → Banks S} (h : ∀ j, Can S (f j)) :
    Can S (unionBanks f) := by
  induction n with
  | zero =>
    apply Can.free
    rintro _ _ ⟨j,_⟩
    exact Fin.elim0 j
  | succ n ih =>
    have k := ih (f:=fun j => f j.succ) (fun j => h j.succ)
    apply ((h 0).both k).provides
    rintro i u ⟨j,e⟩
    cases j using Fin.cases with
    | zero => exact Or.inl (Or.inl e)
    | succ j => exact Or.inl (Or.inr ⟨j,e⟩)

theorem get_all {S : Stage} {f : Fin n → Banks S} {i : S.Shape} {s : Bank (S.In i)}
    (h : Feeds s (unionBanks f i)) (j : Fin n) : Feeds s (f j i) :=
  fun u hu => h u ⟨j,hu⟩

theorem twos_cost {a : (d : Samples) → Digit (digits d)}
    (h : Integer (fun d => (a d).val)) :
    N problem8 (fun i x => twos (a ⟨i,x⟩)) := by
  have v := (prec_linear.add (Linear.const _ 9)).pow.cast
  have u : Z problem8 (fun i x => (a ⟨i,x⟩).val) := h
  apply (N.ite (u.lt (Z.const _ 0)) (u.add v).plus u.plus).congr
  intro i x
  simp only [decide_eq_true_eq,twos,digits,Nat.cast_pow,Nat.cast_ofNat]

abbrev Words := (d : Samples) → Code (digits d)
def groups (w : Words) (j : Fin 63) : Banks problem8 :=
  data (S:=problem8) (fun i x => twos (fields (w ⟨i,x⟩).2 j))

def outputBank (w : Words) : Banks problem8 :=
  fun i => {(fun x => (w ⟨i,x⟩).1)} ∪ unionBanks (groups w) i

theorem WordCost.build {w : Words} (h : WordCost w) : Can problem8 (outputBank w) :=
  (B.build h.1).both (collect (f:=groups w) fun j =>
    (twos_cost (a:=fun d => fields (w d).2 j) (h.2.field j)).build)

theorem read_outputs {w : Words} {i : Sizes} {s : Bank (Sample i)}
    (h : Feeds s (outputBank w i)) :
    Present s (fun x => write (p:=prec i) (w ⟨i,x⟩)) := by
  have hs : Has s (fun x => (w ⟨i,x⟩).1) := h _ (Or.inl rfl)
  have f (j : Fin 63) : Word s (fun x => twos (p:=prec i) (fields (w ⟨i,x⟩).2 j)) :=
    fun k => h _ (Or.inr ⟨j,k,rfl⟩)
  exact emit (I:=Sample i) (s:=s) (p:=prec i) (w:=fun x => w ⟨i,x⟩) hs f

end SU8.OutputCost
