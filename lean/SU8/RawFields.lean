import SU8.LogBudget
import SU8.FinitePorts
import SU8.PrecisionPrefix

/-! Variable-length input. Each unsigned field starts with its unary bit length and
stores the digits from least to most significant. Reading a field pads it to the
common port width. -/
open SU8.Net SU8.Generator
namespace SU8.Serial
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {L p k n w : ℕ}
def bits (w x : ℕ) := List.ofFn (fun i : Fin w => x.testBit i.val)

theorem bits_length (w x : ℕ) : (bits w x).length = w := List.length_ofFn

theorem bits_zero (w : ℕ) : bits w 0 = List.replicate w false := by
  apply List.ext_getElem (by rw [bits_length,List.length_replicate])
  intro i _ _
  simp [bits]

theorem pad {x : ℕ} (h : width x ≤ w) :
    bits (width x) x ++ List.replicate (w-width x) false = bits w x := by
  apply List.ext_getElem (by rw [List.length_append,bits_length,List.length_replicate,
    bits_length,Nat.add_sub_of_le h])
  intro j _ _
  by_cases a : j < width x
  · rw [List.getElem_append_left (by rw [bits_length];exact a)]
    simp only [bits,List.getElem_ofFn]
  rw [List.getElem_append_right (by rw [bits_length];omega)]
  have t := Nat.testBit_lt_two_pow (x:=x) (i:=j)
    ((width_lt x).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [bits,t]

def packNat (x : ℕ) :=
  List.replicate (width x) false ++ true :: bits (width x) x

theorem pack_length (x : ℕ) : (packNat x).length = 2*width x+1 := by
  rw [packNat,List.length_append,List.length_replicate,List.length_cons,bits_length]
  omega

structure Read where
  value : List Bool
  rest : List Bool
  work : ℕ

def readNat (w : ℕ) (u : List Bool) : Read :=
  let d := WireFormat.zeros u
  let b := u.drop (d+1)
  ⟨b.take d ++ List.replicate (w-d) false,b.drop d,2*(2*d+1)+w⟩

theorem readNat_spec (w x : ℕ) (u : List Bool) (h : width x ≤ w) :
    readNat w (packNat x ++ u) =
      ⟨bits w x,u,2*(packNat x).length+w⟩ := by
  have a : (bits (width x) x ++ u).take (width x) = bits (width x) x := by
    simpa only [bits_length] using (List.take_left (l₁:=bits (width x) x) (l₂:=u))
  have b : (bits (width x) x ++ u).drop (width x) = u := by
    simpa only [bits_length] using (List.drop_left (l₁:=bits (width x) x) (l₂:=u))
  rw [pack_length]
  simp only [packNat,readNat,List.append_assoc,List.cons_append,(WireFormat.strip _ _).1,
    (WireFormat.strip _ _).2,a,b,pad h]

end SU8.Serial
