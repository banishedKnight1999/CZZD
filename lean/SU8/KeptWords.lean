import SU8.RawStage
import SU8.InputLayout

/-! Compile the first pass from the original matrix. The saved signs and magnitudes
fit in 47p bits for every admissible input. -/
open SU8.Reply SU8.BitNetwork SU8.Net Matrix
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.Circuit
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {p L : ℕ} {R : Input} {U : Proxy.M 7}
open SU8.UniformCompiler

def kept (p : ℕ) (R : Input) : InputKey → ℕ
  | .prec => p
  | .length => 0
  | .entry i j b s =>
    let z := savedAt p R i j b
    if s = 0 then z.toNat else if s = 1 then (-z).toNat else 0

def stored (i : Sizes) : Bank (Sample i) := {f | ∃ q : InputKey,
  f ∈ register (fun x : Sample i => kept i.2.val x.val q)}

theorem kept_small (i : Sizes) (x : Sample i) (q : InputKey) :
    kept i.2.val x.val q < 2^(47*i.2.val) := by
  have hi := i.2.property
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) (show i.2.val+46 ≤ 47*i.2.val by omega))
  cases q with
  | prec => exact (Nat.le_add_right _ _).trans_lt Nat.lt_two_pow_self
  | length => exact Nat.two_pow_pos _
  | entry j k b s =>
    obtain ⟨U,hu,h⟩ := x.property.2
    have e := saved_limit h hu.1 j k b
    have v : (savedAt i.2.val x.val j k b).natAbs < 2^(i.2.val+46) := by
      exact_mod_cast (show ((savedAt i.2.val x.val j k b).natAbs:ℤ) < 2^(i.2.val+46)
        by simpa using e)
    simp only [kept]
    split
    · omega
    split <;> omega

theorem kept_access (q : InputKey) :
    N original (fun i x => kept i.2.val x.val q) := by
  cases q with
  | prec => exact original_linear.value
  | length => exact N.const _ _
  | entry j k b s =>
    have t : Z original (fun i x => savedAt i.2.val x.val j k b) := by
      cases b
      · exact (read_matrix j k).re
      · exact (read_matrix j k).im
    by_cases a : s = 0
    · simpa only [kept,if_pos a] using t.plus
    by_cases d : s = 1
    · simpa only [kept,if_neg a,if_pos d] using t.minus
    simpa only [kept,if_neg a,if_neg d] using N.const original 0

theorem Can.pool {m : ℕ} {S : Stage} {f : Fin m → Banks S} (h : ∀ j, Can S (f j)) :
    Can S (fun i => {u | ∃ j, u ∈ f j i}) := by
  induction m with
  | zero =>
    apply Can.free
    rintro _ _ ⟨j,_⟩
    exact Fin.elim0 j
  | succ n ih =>
    have k := ih (f:=fun j => f j.succ) (fun j => h j.succ)
    apply ((h 0).both k).provides
    rintro i u ⟨j,e⟩
    cases j using Fin.cases with
    | zero => exact Or.inl (Or.inl e)
    | succ j => exact Or.inl (Or.inr ⟨j,e⟩)

theorem first_pass : Can original stored := by
  let f : Fin 386 → Banks original := fun j =>
    data (S:=original) (fun i x => kept i.2.val x.val (keyAt j))
  apply (Can.pool (f:=f) (fun j => (kept_access (keyAt j)).build)).provides
  rintro i u ⟨q,e⟩
  have h : location q < 386 := layout.fits q
  refine Or.inl ⟨⟨location q,h⟩,?_⟩
  dsimp only [f,data]
  rw [keyAt_location]
  exact e

end SU8.Circuit
