import SU8.ProxyStage
import SU8.SavedLimit
import SU8.MatrixInput
import SU8.PublicKeys

/-! The circuit takes the rational matrix alone. The nearby ideal
unitary in the input promise is never an input register. -/
open SU8.BitNetwork SU8.Reply SU8.ProxyProgram
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.Circuit
set_option maxHeartbeats 1350000
set_option maxRecDepth 10000

abbrev Sizes := ℕ × {p : ℕ // 1 ≤ p}

def ValidInput (L p : ℕ) (R : Input) :=
  (∀ j k, PaperInput.fits L (R j k).1 ∧ PaperInput.fits L (R j k).2) ∧
  ∃ U : Proxy.M 7, FixedProxy.certified U ∧ ‖asMatrix R-U‖ ≤ 1/2^(p+37)

abbrev Sample (i : Sizes) := {R : Input // ValidInput i.1 i.2.val R}

def readWires {I : Type} (q : I → ℚ) : Bank I :=
  (register (fun x => (q x).num.toNat) ∪ register (fun x => (-(q x).num).toNat)) ∪
    register (fun x => (q x).den)

def inputWires (i : Sizes) : Bank (Sample i) := {f | ∃ j k,
  f ∈ readWires (fun x : Sample i => (x.val j k).1) ∪
      readWires (fun x : Sample i => (x.val j k).2)}

def original : Stage where
  Shape := Sizes
  In := Sample
  bits i := i.1 + i.2.val
  pos i := i.2.property.trans (Nat.le_add_left _ _)
  base := inputWires
  Key := Net.InputKey
  read i x := Net.source i.1 i.2.val x.val

def originalPrecision : original.Shape → ℕ := fun i => i.2.val
def lengthIn : original.Shape → ℕ := fun i => i.1
def originalInput : Val original Input := fun _ x => x.val

theorem original_linear : Linear original originalPrecision :=
  Linear.read Net.InputKey.prec (fun _ _ => rfl) (fun _ => Nat.le_add_left _ _)

theorem length_linear : Linear original lengthIn :=
  Linear.read Net.InputKey.length (fun _ _ => rfl) (fun _ => Nat.le_add_right _ _)

theorem read_access {S : Stage} {q : Val S ℚ} {l : S.Shape → ℕ}
    (v : Linear S l) (h : ∀ i x, PaperInput.fits (l i) (q i x))
    (e : ∀ i, Feeds (S.base i) (readWires (q i))) (s : Fin 3 → S.Key)
    (b : ∀ i x k, S.read i x (s k) = Net.component (q i x) k) : Readable S q := by
  constructor
  · apply Z.of_build v.pow
    · intro i x
      have u := (h i x).1
      change (q i x).num.natAbs ≤ 2^l i
      exact_mod_cast (show ((q i x).num.natAbs:ℤ) ≤ 2^l i by simpa using u)
    · exact Can.free fun i => (join.mp (e i)).1
    · exact fun u => Uniform.reader (s 0) u (fun i x => b i x 0)
    · exact fun u => Uniform.reader (s 1) u (fun i x => b i x 1)
  · apply v.pow.smaller
    · intro i x;exact_mod_cast (h i x).2
    · exact Can.free fun i => (join.mp (e i)).2
    · exact fun u => Uniform.reader (s 2) u (fun i x => b i x 2)

structure RawEntries (S : Stage) (R : Val S Input) : Prop where
  re : ∀ j k, Readable S (fun i x => (R i x j k).1)
  im : ∀ j k, Readable S (fun i x => (R i x j k).2)

theorem original_reads : RawEntries original originalInput :=
  ⟨fun j k => read_access length_linear (fun _ x => (x.property.1 j k).1)
      (fun _ _ h => Or.inl ⟨j,k,Or.inl h⟩) (Net.InputKey.entry j k false) (fun _ _ _ => rfl),
   fun j k => read_access length_linear (fun _ x => (x.property.1 j k).2)
      (fun _ _ h => Or.inl ⟨j,k,Or.inr h⟩) (Net.InputKey.entry j k true) (fun _ _ _ => rfl)⟩

theorem RawEntries.grid {S : Stage} {R : Val S Input} {p : S.Shape → ℕ}
    (h : RawEntries S R) (e : Linear S p) :
    GM S (fun i x => Reply.saved (p i) (R i x)) :=
  fun j k => ⟨(h.re j k).read e,(h.im j k).read e⟩

theorem read_matrix :
    GM original (fun i x => Reply.saved (originalPrecision i) (originalInput i x)) :=
  original_reads.grid original_linear

end SU8.Circuit
