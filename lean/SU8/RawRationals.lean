import SU8.RawFields

/-! Decoding the sign into two nonnegative numerators produces exactly the three
words consumed by the rounding pass. -/
open SU8.Net SU8.Generator
namespace SU8.Serial
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {L p k n w : ℕ}
def packQ (q : ℚ) :=
  decide (q.num < 0) :: (packNat q.num.natAbs ++ packNat q.den)

theorem qlength (q : ℚ) :
    (packQ q).length = 2*width q.num.natAbs + 2*width q.den + 3 := by
  rw [packQ,List.length_cons,List.length_append,pack_length,pack_length]
  omega

theorem qfits {q : ℚ} (h : (packQ q).length ≤ L) : PaperInput.fits L q := by
  rw [qlength] at h
  have m : q.num.natAbs < 2^L := (width_lt _).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have d : q.den < 2^L := (width_lt _).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  constructor
  · rw [← Int.natCast_natAbs]
    exact_mod_cast m.le
  exact_mod_cast d.le

def spread (w : ℕ) (q : ℚ) :=
  bits w (component q 0) ++ bits w (component q 1) ++ bits w (component q 2)

def readQ (w : ℕ) : List Bool → Read
  | [] => ⟨[],[],0⟩
  | s::b =>
    let x := readNat w b
    let d := readNat w x.rest
    let z := List.replicate w false
    let v := if s then z ++ x.value else x.value ++ z
    ⟨v ++ d.value,d.rest,2+x.work+d.work+3*w⟩

theorem signed (w : ℕ) (q : ℚ) :
    (if decide (q.num < 0) then List.replicate w false ++ bits w q.num.natAbs
     else bits w q.num.natAbs ++ List.replicate w false) =
      bits w (component q 0) ++ bits w (component q 1) := by
  change _ = bits w q.num.toNat ++ bits w (-q.num).toNat
  rw [← bits_zero]
  split
  · rename_i h
    simp only [decide_eq_true_eq] at h
    rw [show q.num.toNat = 0 by omega, show (-q.num).toNat = q.num.natAbs by omega]
  · rename_i h
    simp only [decide_eq_true_eq] at h
    rw [show (-q.num).toNat = 0 by omega, show q.num.toNat = q.num.natAbs by omega]

theorem readQ_spec (w : ℕ) (q : ℚ) (u : List Bool) (h : (packQ q).length ≤ w) :
    readQ w (packQ q ++ u) = ⟨spread w q,u,2*(packQ q).length+5*w⟩ := by
  rw [qlength] at h
  rw [packQ,List.cons_append,List.append_assoc,readQ,
    readNat_spec _ _ _ (by omega),readNat_spec _ _ _ (by omega)]
  simp only [signed,List.length_cons,List.length_append,spread]
  congr 1
  omega

end SU8.Serial
