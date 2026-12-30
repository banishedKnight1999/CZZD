import SU8.IsolationStage

/-! A single circuit produces the count of disk representatives,
their scaled centres and the requested digits of all real parts. -/
open Polynomial
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {p q : Val S ℤ[X]} {k : S.Shape → ℕ}

open SU8.RootIsolation
variable {u v : Val S G} {l m : S.Shape → ℕ}

def window (S : Stage) (b : ℕ → Banks S) (m : ℕ) : Banks S :=
  fun i => {f | ∃ j, j < m ∧ f ∈ b j i}

theorem Can.gather (m : ℕ) {b : ℕ → Banks S} (h : ∀ j, j < m → Can S (b j)) :
    Can S (window S b m) := by
  induction m with
  | zero =>
    apply Can.free
    rintro _ _ ⟨j,w,_⟩;omega
  | succ m ih =>
    apply ((ih fun j hj => h j (by omega)).both (h m (by omega))).provides
    rintro i f ⟨j,hj,g⟩
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|lt
    · exact Or.inl (Or.inr g)
    · exact Or.inl (Or.inl ⟨_,lt,g⟩)

def centres (u : Val S G) : Banks S := fun i =>
  signed (S:=S) (fun j x => (u j x).re) i ∪ signed (S:=S) (fun j x => (u j x).im) i

theorem Gaussian.build (h : Gaussian S u) : Can S (centres (S:=S) u) := h.re.build.both h.im.build

def listed (S : Stage) (p : Val S ℤ[X]) (n : ℕ) (l : S.Shape → ℕ) (j : ℕ) : Val S G :=
  fun i x => (initial n (l i) (p i x))[j]?.getD default

def registers (S : Stage) (p : Val S ℤ[X]) (n : ℕ) (l k : S.Shape → ℕ)
    (j : ℕ) : Banks S := fun i =>
  centres (S:=S) (listed S p n l j) i ∪
    signed (S:=S) (fun t x => digits n (l t) (p t x) (listed S p n l j t x) (k t)) i

def output (S : Stage) (p : Val S ℤ[X]) (n : ℕ) (l k : S.Shape → ℕ)
    (m : ℕ) : Banks S := fun i =>
  register (fun x => (initial n (l i) (p i x)).length) ∪ window S (registers S p n l k) m i

theorem Poly.output (h : Poly S p) (d : Linear S l) (e : Linear S k) (n m : ℕ) :
    Can S (Circuit.output S p n l k m) := by
  have v := h.initial d n
  refine v.length.build.both (Can.gather (b:=registers S p n l k) m ?_)
  intro j _
  have b : Gaussian S (listed S p n l j) :=
    v.entry (Gaussian.closed S) (Gaussian.const S default) j
  exact b.build.both (h.digits d b e n).build

end SU8.Circuit
