import SU8.CorrectOutput

/-! Theorem 2 at the Boolean gate level. The cost constants are
fixed before choosing the precision, the matrix or its target. -/
open Matrix SU8.Reply SU8.Encoding SU8.Circuit SU8.CompilerRun
open SU8.Word SU8.PhysicalAudit SU8.OutputCost SU8.Budget
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.EndToEnd
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
open SU8.BitCost

def fitsInput (L : ℕ) (R : Input) :=
  ∀ i j, PaperInput.fits L (R i j).1 ∧ PaperInput.fits L (R i j).2

def sampleOf {L p : ℕ} {R : Input} {U : Proxy.M 7} (hp : 1 ≤ p)
    (hL : fitsInput L R) (hu : Uᴴ*U=1) (hd : U.det=1)
    (hin : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) : Samples :=
  ⟨(L,⟨p,hp⟩),R,hL,U,⟨hu,hd⟩,hin⟩

def Optimal : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (D : List Bool → Proxy.M 7) (l : ℕ),
    (∀ U : Proxy.M 7, Uᴴ*U=1 → U.det=1 →
      ∃ b : List Bool, b.length ≤ l ∧ ‖D b-U‖ ≤ ε) →
    63*precision ε ≤ l+1890

theorem minimum : Optimal := fun _ h g => WireFormat.optimal h g

theorem theorem2_circuit :
    ∃ C e : ℕ, Optimal ∧
    ∀ (ε : ℝ) (h₀ : 0 < ε) (h₁ : ε < 1) (L : ℕ),
      let p := precision ε
      let hp := (precision_bounds h₀ h₁).1
      Cost (L,⟨p,hp⟩) (fast C e (L+p)) ∧
      (∀ D : ℕ, L ≤ D*p →
        Cost (L,⟨p,hp⟩) (fast (C*(D+1)*(Nat.log 2 (D+1)+2)^e) e p)) ∧
      ∀ (R : Input) (U : Proxy.M 7) (hL : fitsInput L R) (hu : Uᴴ*U=1) (hd : U.det=1)
        (hin : ‖asMatrix R-U‖ ≤ 1/2^(p+37)),
        let d := sampleOf hp hL hu hd hin
        Correct d U ∧ ‖value d-U‖ ≤ (OutputCost.certificate d:ℝ) ∧
          (OutputCost.certificate d:ℝ) < eta p ∧ eta p ≤ ε := by
  obtain ⟨C,e,h⟩ := total_cost
  refine ⟨C,e,minimum,?_⟩
  intro ε h₀ h₁ L p hp
  have g := h (L,⟨p,hp⟩)
  refine ⟨g,?_,?_⟩
  · intro D u
    have b : L+p ≤ (D+1)*p := by rw [add_mul,one_mul];omega
    exact g.pad ((fast_mono C e b).trans (fast_scale _ _ (by omega) hp))
  intro R U hL hu hd hin d
  have r := correct d U hin
  exact ⟨r,r.estimate,r.precision,(precision_bounds h₀ h₁).2.1⟩

end SU8.EndToEnd
