import SU8.RegisterBundle

/-! Generate the grid from raw ports exactly once and expose only its bounded
coordinates and precision to the next program. -/
open SU8.Net SU8.Board SU8.Program SU8.Wiring SU8.Circuit SU8.Reply
namespace SU8.UniformCompiler
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {L p k n : ℕ}
structure Loader where
  scale : ℕ
  pos : 1 ≤ scale
  operations : Fin 386 → Expr

def Loader.sheet (b : Loader) (n : ℕ) : Sheet :=
  column ⟨n,b.scale⟩ b.operations

def Rounds (b : Loader) :=
  ∀ i : Sizes, ∀ x : Sample i, ∀ j : Fin 386,
    (b.operations j).eval ⟨i.1+i.2.val,b.scale⟩ (source i.1 i.2.val x.val) =
      kept i.2.val x.val (keyAt j)

theorem loader_exists : ∃ b : Loader, Rounds b := by
  choose f d e using fun j : Fin 386 => (kept_access (keyAt j)).program
  let k := Finset.univ.sup d + 1
  have h (j : Fin 386) : d j ≤ k :=
    (Finset.le_sup (f:=d) (Finset.mem_univ j)).trans (Nat.le_succ _)
  exact ⟨⟨k,by unfold k;omega,f⟩,fun i x j => e j i x k (h j)⟩

theorem Rounds.ready {b : Loader} (e : Rounds b) (i : Sizes) (x : Sample i)
    (h : 47 ≤ k) :
    Ready ⟨i.2.val,k⟩ layout (kept i.2.val x.val)
      ((b.sheet (i.1+i.2.val)).run (registers i.1 i.2.val x.val)) := by
  intro q
  let j : Fin 386 := ⟨layout.index q,layout.fits q⟩
  have v : keyAt j.val = q := keyAt_location _
  let l : Limits := ⟨i.1+i.2.val,b.scale⟩
  have g : Regular l := ⟨original.pos i,b.pos⟩
  have a := UniformCompiler.ready i.2.property b.pos x.property.1
  have d := lower_eval g layout (b.operations j) _ _ a
  have t := (kept_small i x q).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right i.2.val h))
  exact (column_get l _ b.operations j).trans
    (d.trans ((e i x j).trans (by rw [v];exact (cut_eq t).symm)))

theorem Loader.quasi (b : Loader) : BitNetwork.Quasi (fun n => (b.sheet n).fee) :=
  column_quasi b.pos b.operations

end SU8.UniformCompiler
