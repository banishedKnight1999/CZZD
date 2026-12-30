import SU8.CSDReference

/-! Solve the Hermitian problem in decreasing order and
fix its basis by projected columns. The result is independent of
the auxiliary basis used in the solve. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open Matrix SU8.Selection SU8.Rotation SU8.Fiber SU8.ParamLine SU8.Global SU8.Marker

open SU8.OrderedBasis

theorem tags_ok {D : Type} {F : Domain D} {z : D → Spectrum} (h : Ok F z) :
    Ok F (fun d => tags (z d)) := Ok.array fun j => (h.entry j).real.cx

def Spectral (d : Samples) (p : Spectrum × M4) :=
  Antitone p.1 ∧ Shows (up d) (tags p.1) p.2

theorem spectral_test : Formula live Spectral := by
  intro D F e y h t
  have b : Test F (fun d => Antitone (y d).1) := by
    apply (Test.univ (w:=fun i d => ∀ j, i ≤ j → (y d).1 j ≤ (y d).1 i) (fun i =>
      Test.univ (w:=fun j d => i ≤ j → (y d).1 j ≤ (y d).1 i) (fun j =>
        (Test.const F _).imp ((t.fst.entry j).real.le (t.fst.entry i).real)))).congr
    intro d;constructor
    · intro g i j hij;exact g i j hij
    exact fun g _ _ hij => g hij
  exact b.and (Shows.test (up_cost.pull h) (tags_ok t.fst) t.snd)

theorem spectral_exists (d : Samples) : ∃ p, Spectral d p := by
  obtain ⟨r⟩ := reference d
  exact ⟨(eigen r.u,r.A),sorted_eigen _,r.blocks.1⟩

theorem same_values {d : Samples} {z w : Spectrum × M4} (a : Spectral d z) (b : Spectral d w) :
    z.1 = w.1 := by
  have e := Shows.sorted (fun x : ℂ => (OrderDual.toDual x.re)) (c:=tags z.1) (d:=tags w.1)
    a.1 b.1 a.2 b.2
  exact e

def seed : Samples → Spectrum × M4 :=
  (spectral_test.witness (selectable problem8) spectral_exists).choose

theorem seed_ok : Ok live seed ∧ ∀ d, Spectral d (seed d) :=
  (spectral_test.witness (selectable problem8) spectral_exists).choose_spec

def values (d : Samples) := (seed d).1
def A0 (d : Samples) := ordered (seed d).2 (tags (values d))

theorem values_cost : Ok live values := seed_ok.1.fst
theorem A0_cost : Ok live A0 :=
  columns_cost seed_ok.1.snd (tags_ok values_cost) (fun d => (seed_ok.2 d).2.1) 4

theorem A0_spectrum (d : Samples) : Shows (up d) (tags (values d)) (A0 d) :=
  (seed_ok.2 d).2.columns 4

theorem spectral_canonical {d : Samples} {z : Spectrum × M4} (a : Spectral d z) :
    values d = z.1 ∧ A0 d = ordered z.2 (tags z.1) := by
  have e : values d = z.1 := same_values (seed_ok.2 d) a
  refine ⟨e,?_⟩
  have u := a.2
  rw [← e] at u ⊢
  exact canonical (seed_ok.2 d).2 u

theorem Reference.values {d : Samples} (r : Reference d) : CompilerRun.values d = eigen r.u :=
  same_values (w:=(eigen r.u,r.A)) (seed_ok.2 d) ⟨sorted_eigen _,r.blocks.1⟩

end SU8.CompilerRun
