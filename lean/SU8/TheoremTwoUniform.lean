import SU8.TheoremTwoNet
import SU8.TwoPassClock

/-! One fixed plan handles every input length and precision. The first stage
computes the saved integer grid. The second synthesizes and checks the circuit. -/
open Matrix SU8.Reply SU8.Encoding SU8.Circuit SU8.CompilerRun
open SU8.Word SU8.PhysicalAudit SU8.OutputCost SU8.Budget
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.EndToEnd
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
open SU8.Net SU8.BitCost SU8.UniformCompiler SU8.WireFormat

def Faithful (c : TwoPass) :=
  Rounds c.reader ∧ ∀ i : Sizes, ∀ x : Sample i, CoreOutput c.core i.2.val x.val (result ⟨i,x⟩) (report ⟨i,x⟩)

theorem fixed_plan : ∃ c : TwoPass, Faithful c := by
  let f : Fin 63 → Val problem8 ℕ := fun j i x =>
    twos (fields (result ⟨i,x⟩).2 j)
  have h (j : Fin 63) : N problem8 (f j) :=
    twos_cost (a:=fun d => fields (result d).2 j) (emitted_field j)
  obtain ⟨b,r⟩ := loader_exists
  obtain ⟨c,d,w⟩ := bundle (s:=fun i x => (result ⟨i,x⟩).1)
    (q:=fun i x => report ⟨i,x⟩) (f:=f) result_cost.1 report_cost h
  exact ⟨⟨b,c,d⟩,r,w⟩

theorem Faithful.implementation {c : TwoPass} (h : Faithful c) (i : Sizes) :
    Implements i (c.compile i.1 i.2.val) := by
  refine ⟨(c.bounds _ _ i.2.property).1,fun x => ?_⟩
  exact two_pass_eval (i:=i) (x:=x) (c:=c) h.1 (h.2 i x)

theorem theorem2_uniform :
    ∃ (c : TwoPass) (C e : ℕ), Faithful c ∧ Optimal ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ L : ℕ,
      let p := precision ε
      let m := c.compile L p
      eta p ≤ ε ∧ m.valid ∧ ingress (L+p)+m.ticks ≤ c.work L p ∧
        c.work L p ≤ fast C e (L+p) ∧
        (∀ D : ℕ, L ≤ D*p → m.ticks ≤ fast (C*(D+1)*(Nat.log 2 (D+1)+2)^e) e p) ∧
        ValidAt p L (fun R => c.run L p (ports R)) := by
  obtain ⟨c,h⟩ := fixed_plan
  obtain ⟨C,e,t⟩ := c.rate
  refine ⟨c,C,e,h,minimum,?_⟩
  intro ε h₀ h₁ L p m
  have hp : 1 ≤ p := (precision_bounds h₀ h₁).1
  let i : Sizes := (L,⟨p,hp⟩)
  obtain ⟨g,l⟩ := c.bounds L p hp
  refine ⟨(precision_bounds h₀ h₁).2.1,g,l,t L p hp,?_,verify_port (i:=i) (h.implementation i)⟩
  intro D v
  have b : L+p ≤ (D+1)*p := by rw [add_mul,one_mul];omega
  exact (Nat.le_add_left _ _).trans (l.trans ((t L p hp).trans
    ((fast_mono C e b).trans (fast_scale _ _ (by omega) hp))))

end SU8.EndToEnd
