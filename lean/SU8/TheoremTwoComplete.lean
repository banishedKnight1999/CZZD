import SU8.CheckerCorrect
import SU8.BitAlgorithmCost

/-! A fixed pair of finite generators compiles rational inputs
at every positive precision. -/
open Matrix SU8.Reply SU8.Encoding SU8.Circuit SU8.CompilerRun
open SU8.Word SU8.PhysicalAudit SU8.OutputCost SU8.Budget
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.EndToEnd
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
open SU8.Generator SU8.UniformCompiler SU8.BitCost SU8.Serial
open SU8.Algorithm (request compiler operations Accounted)

theorem theorem2 :
    ∃ (g : GeneratorPair) (C e : ℕ), Optimal ∧
    (∃ c : TwoPass, Faithful c ∧ Makes c g) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ R : Input,
      let p := precision ε
      let L := (packet R).length
      let s := compiler g (request p R)
      eta p ≤ ε ∧ Accounted g p R ∧
      operations g L p ≤ fast C e (L+p) ∧
      operations g L p ≤ fast (C*3*(Nat.log 2 3+2)^e) e (payload R+p) ∧
      (∀ D : ℕ, L ≤ D*p →
        operations g L p ≤ fast (C*(D+1)*(Nat.log 2 (D+1)+2)^e) e p) ∧
      ∀ U : Proxy.M 7, Uᴴ*U=1 → U.det=1 → ‖asMatrix R-U‖ ≤ 1/2^(p+37) →
        Tracks p s R U ∧ Verified p s R U ∧ IntegerVerifier.accept p R s.1 s.2 = true := by
  obtain ⟨c,h⟩ := fixed_plan
  obtain ⟨g,v⟩ := makes c
  obtain ⟨C,e,d⟩ := Algorithm.cost v
  refine ⟨g,C,e,minimum,⟨c,h,v⟩,?_⟩
  intro ε h₀ h₁ R p L s
  have hp : 1 ≤ p := (precision_bounds h₀ h₁).1
  have cost := d L p hp
  refine ⟨(precision_bounds h₀ h₁).2.1,Algorithm.accounted g p R,cost,
    Algorithm.short_packet hp R cost,
    fun _ => Algorithm.short_input hp cost,?_⟩
  intro U hu hd hin
  have w := exact_run h v hp R U hu hd hin
  dsimp only [s]
  rw [Algorithm.binary_eq g hp R]
  exact ⟨w,tracks_verified w,checker_complete hp w⟩

end SU8.EndToEnd
