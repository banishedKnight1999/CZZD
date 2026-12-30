import SU8.TheoremTwoComplete
import SU8.BitControl

/-! Theorem 2. The program, control alphabet and cost constants
are fixed before the input. The running time counts bit operations up
to the first halt. -/
open Matrix SU8.Reply SU8.Encoding SU8.Circuit SU8.CompilerRun
open SU8.Word SU8.PhysicalAudit SU8.OutputCost SU8.Budget
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.EndToEnd
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
open SU8.Generator SU8.UniformCompiler SU8.BitCost SU8.Serial
open SU8.Algorithm (request compiler)
open SU8.BitRAM (execution Halts codeFor)

def Measured (P : BitRAM.Code) (w : List Bool) (s : Strs) (m : ℕ) :=
  Halts P w s m ∧
    (∀ n ≥ m, BitRAM.result (execution P w n) = some s ∧ (execution P w n).spent = m) ∧
    (∀ s' m', Halts P w s' m' → s' = s ∧ m' = m)

theorem measured {P : BitRAM.Code} {w : List Bool} {s : Strs} {m : ℕ}
    (h : Halts P w s m) : Measured P w s m :=
  ⟨h,fun _ => h.stable,fun _ _ e => e.unique h⟩

theorem fixed_bits {c : TwoPass} {g : GeneratorPair} (v : Makes c g) :
    ∃ C e, ∀ p, 1 ≤ p → ∀ R : Input,
      ∃ m ≤ fast C e ((packet R).length+p),
      Measured (codeFor g) (request p R) (compiler g (request p R)) m := by
  obtain ⟨a,t⟩ := BitRAM.bit_exec g
  obtain ⟨C,e,u⟩ := BitRAM.paid v a
  refine ⟨C,e,?_⟩
  intro p hp R
  obtain ⟨m,d,h⟩ := (t hp R).halts
  exact ⟨m,d.trans (u _ _ hp),measured h⟩

theorem theorem2_bit :
    ∃ (P : BitRAM.Code) (g : GeneratorPair) (C e : ℕ), Optimal ∧
    (∃ c : TwoPass, Faithful c ∧ Makes c g) ∧ P = codeFor g ∧
    (∀ w n, (execution P w n).stack ⊆ BitRAM.book [] P) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ R : Input,
      let p := precision ε
      let L := (packet R).length
      let s := compiler g (request p R)
      eta p ≤ ε ∧
      (∃ m, Measured P (request p R) s m ∧ m ≤ fast C e (L+p) ∧
        m ≤ fast (C*3*(Nat.log 2 3+2)^e) e (payload R+p) ∧
        ∀ D : ℕ, L ≤ D*p → m ≤ fast (C*(D+1)*(Nat.log 2 (D+1)+2)^e) e p) ∧
      ∀ U : Proxy.M 7, Uᴴ*U=1 → U.det=1 → ‖asMatrix R-U‖ ≤ 1/2^(p+37) →
        Tracks p s R U ∧ Verified p s R U ∧ IntegerVerifier.accept p R s.1 s.2 = true := by
  obtain ⟨g,_,_,low,⟨c,h,v⟩,d⟩ := theorem2
  obtain ⟨C,e,k⟩ := fixed_bits v
  refine ⟨_,g,C,e,low,⟨c,h,v⟩,rfl,BitRAM.finite_control _,?_⟩
  intro ε h₀ h₁ R p L s
  have hp : 1 ≤ p := (precision_bounds h₀ h₁).1
  obtain ⟨m,u,t⟩ := k p hp R
  obtain ⟨a,_,_,_,_,i⟩ := d ε h₀ h₁ R
  refine ⟨a,⟨m,t,u,?_,?_⟩,i⟩
  · have j := (compact_bound R).2
    exact u.trans ((fast_mono _ _ (by omega : L+p ≤ 3*(payload R+p))).trans
      (fast_scale _ _ (by decide) (by omega)))
  intro D hd
  have j : L+p ≤ (D+1)*p := by rw [add_mul,one_mul];omega
  exact u.trans ((fast_mono _ _ j).trans (fast_scale _ _ (by omega) hp))

end SU8.EndToEnd
