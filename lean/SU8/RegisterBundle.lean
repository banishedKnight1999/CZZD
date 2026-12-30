import SU8.CompilerClock

/-! A finite family of programs has one common register width. The scale is chosen
independently of the input length and the requested precision. -/
open SU8.Net SU8.Board SU8.Program SU8.Wiring SU8.Circuit SU8.Reply
namespace SU8.UniformCompiler
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {L p k n : ℕ}
def RealizesOutput (c : Plan) (s : Val problem8 Bool) (q : Val problem8 ℕ)
    (f : Fin 63 → Val problem8 ℕ) :=
  ∀ i : Sizes, ∀ x : Sample i,
    let l : Limits := ⟨i.2.val,c.scale⟩
    let r := kept i.2.val x.val
    c.sign.eval l r = (s i x).toNat ∧ c.check.eval l r = q i x ∧
      ∀ j, (c.fields j).eval l r = f j i x

theorem bundle {s : Val problem8 Bool} {q : Val problem8 ℕ} {f : Fin 63 → Val problem8 ℕ}
    (hs : B problem8 s) (hq : N problem8 q) (hf : ∀ j, N problem8 (f j)) :
    ∃ c : Plan, 47 ≤ c.scale ∧ RealizesOutput c s q f := by
  obtain ⟨a,m,h⟩ := hs.program
  obtain ⟨b,r,g⟩ := hq.program
  choose t d e using fun j => (hf j).program
  let z := Finset.univ.sup d
  let k := m+r+z+47
  have a₁ : m ≤ k := by unfold k;omega
  have a₂ : r ≤ k := by unfold k;omega
  have a₃ (j : Fin 63) : d j ≤ k :=
    (Finset.le_sup (f:=d) (Finset.mem_univ j) : d j ≤ z).trans (by unfold k;omega)
  refine ⟨⟨k,by unfold k;omega,a,b,t⟩,show 47 ≤ k by unfold k;omega,fun i x => ?_⟩
  exact ⟨h i x k a₁,g i x k a₂,fun j => e j i x k (a₃ j)⟩

end SU8.UniformCompiler
