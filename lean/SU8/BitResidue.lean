import SU8.BitSubtract
import SU8.WordShift

/-! Uniform gate counts for residue addition, subtraction and
reduction. All inputs of a fixed width use the same comparisons. -/
open SU8.BinaryTransform
namespace SU8.BitNetwork
set_option maxHeartbeats 950000

variable {I : Type} {s t : Bank I} {a b : I → ℕ} {c : Wire I} {n m : ℕ}

theorem Fits.add (ha : Fits n a) (hb : Fits n b) : Fits (n+1) (fun x => a x+b x) := by
  intro x
  dsimp only
  rw [pow_succ]
  have := ha x
  have := hb x
  omega

theorem Fits.sub (ha : Fits n a) (b : I → ℕ) : Fits n (fun x => a x-b x) :=
  fun x => (Nat.sub_le _ _).trans_lt (ha x)

theorem modulus_fits (n : ℕ) : Fits (n+2) (fun _ : I => modulus n) := by
  intro _
  change 2^n+1 < (2:ℕ)^(n+2)
  have : 0 < (2:ℕ)^n := by positivity
  rw [pow_add];omega

theorem plus_bits (ha : Word s a) (hb : Word s b) (fa : Fits (n+1) a) (fb : Fits (n+1) b) :
    ∃ t, Run s (30*(n+3)) t ∧ Word t (fun x => plus n (a x) (b x)) := by
  obtain ⟨t,h,k⟩ := add ha hb fa fb
  obtain ⟨u,e,d,c⟩ := subtract k (number t (modulus n)) (fa.add fb) (modulus_fits n)
  obtain ⟨v,j,r⟩ := select c d (k.mono e) ((fa.add fb).sub _) (fa.add fb)
  refine ⟨v,((h.seq e).seq j).pad (by omega),?_⟩
  convert r using 1
  funext x
  by_cases e : modulus n ≤ a x+b x
  · simp [plus,e,not_lt.mpr e]
  · simp [plus,e,lt_of_not_ge e]

theorem minus_bits (ha : Word s a) (hb : Word s b) (fa : Fits (n+1) a) (fb : Fits (n+1) b) :
    ∃ t, Run s (45*(n+3)) t ∧ Word t (fun x => minus n (a x) (b x)) := by
  obtain ⟨t,h,k,c⟩ := subtract ha hb fa fb
  have hu := (fa.mono (show n+1 ≤ n+2 by omega)).add (modulus_fits n)
  obtain ⟨u,e,q⟩ := add (ha.mono h) (number t (modulus n)) (fa.mono (by omega)) (modulus_fits n)
  obtain ⟨v,j,r,_⟩ := subtract q (hb.mono (h.seq e)) hu (fb.mono (by omega))
  obtain ⟨w,g,o⟩ := select (c.mono (e.seq j)) (k.mono (e.seq j)) r
    ((fa.sub _).mono (by omega)) (hu.sub _)
  refine ⟨w,(((h.seq e).seq j).seq g).pad (by omega),?_⟩
  convert o using 1
  funext x
  simp [minus]

theorem fold_bits (ha : Word s a) (fa : ∀ x, a x ≤ 2^n*2^n) :
    ∃ t, Run s (45*(n+3)) t ∧ Word t (fun x => fold n (a x)) := by
  have h : 0 < (2:ℕ)^n := by positivity
  apply minus_bits (ha.mod n) (ha.div n)
  · intro x
    exact (Nat.mod_lt (a x) h).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · intro x
    have e : a x / 2^n < 2^n+1 := by
      rw [Nat.div_lt_iff_lt_mul h,Nat.succ_mul]
      have := fa x
      omega
    exact e.trans_le (by rw [pow_succ];omega)

end SU8.BitNetwork
