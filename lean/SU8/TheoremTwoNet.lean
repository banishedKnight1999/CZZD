import SU8.PhysicalReply

/-! A program uses only the two public sizes, a finite input interface and truth
tables. No device has access to a target, a disk or an exact real as an input. -/
open Matrix SU8.Reply SU8.Encoding SU8.Circuit SU8.CompilerRun
open SU8.Word SU8.PhysicalAudit SU8.OutputCost SU8.Budget
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.EndToEnd
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
open SU8.Net SU8.BitCost

def ValidAt (p L : ℕ) (a : Input → Strs) :=
  ∀ R : Input, ∀ U : Proxy.M 7, fitsInput L R → Uᴴ*U=1 → U.det=1 →
    ‖asMatrix R-U‖ ≤ 1/2^(p+37) → Verified p (a R) R U

theorem theorem2_net :
    ∃ C e : ℕ, Optimal ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ L : ℕ,
      let p := precision ε
      eta p ≤ ε ∧
      ∃ m : Machine (Address L), m.valid ∧ m.ticks ≤ fast C e (L+p) ∧
        (∀ D : ℕ, L ≤ D*p → m.ticks ≤ fast (C*(D+1)*(Nat.log 2 (D+1)+2)^e) e p) ∧
        ValidAt p L (fun R => m.exec (ports R)) := by
  obtain ⟨C,e,h⟩ := programs
  refine ⟨C,e,minimum,?_⟩
  intro ε h₀ h₁ L p
  have hp : 1 ≤ p := (precision_bounds h₀ h₁).1
  let i : Sizes := (L,⟨p,hp⟩)
  obtain ⟨m,g,t⟩ := h i
  refine ⟨(precision_bounds h₀ h₁).2.1,m,g.1,t,?_,verify_port (i:=i) g⟩
  intro D u
  have b : L+p ≤ (D+1)*p := by rw [add_mul,one_mul];omega
  exact t.trans ((fast_mono C e b).trans (fast_scale _ _ (by omega) hp))

end SU8.EndToEnd
