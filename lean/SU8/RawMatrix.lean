import SU8.RawStream

/-! The 128 real and imaginary parts in row order determine the total input length L
and all 384(L+1) port values. -/
open SU8.Net SU8.Generator
namespace SU8.Serial
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {L p k n w : ℕ}
open SU8.Reply

def slot (i j : Fin 8) (b : Bool) : Fin 128 :=
  ⟨16*i.val+2*j.val+b.toNat,by cases b <;> simp <;> omega⟩

def entry (R : Input) (n : Fin 128) :=
  let i : Fin 8 := ⟨n.val / 16,by omega⟩
  let j : Fin 8 := ⟨n.val % 16 / 2,by omega⟩
  if n.val % 2 = 1 then (R i j).2 else (R i j).1

def entries (R : Input) := List.ofFn (entry R)

theorem at_slot (R : Input) (i j : Fin 8) (b : Bool) :
    (entries R)[(slot i j b).val]? = some (if b then (R i j).2 else (R i j).1) := by
  rw [entries,List.getElem?_ofFn,dif_pos (slot i j b).isLt]
  change some (entry R (slot i j b)) = _
  have hi : (⟨(slot i j b).val/16,by omega⟩ : Fin 8) = i := by
    ext
    cases b <;> simp [slot] <;> omega
  have hj : (⟨(slot i j b).val%16/2,by omega⟩ : Fin 8) = j := by
    ext
    cases b <;> simp [slot] <;> omega
  simp only [entry,hi,hj]
  cases b
  · rw [if_neg (show (slot i j false).val%2 ≠ 1 by simp [slot];omega)]
    rfl
  rw [if_pos (show (slot i j true).val%2 = 1 by simp [slot];omega)]
  rfl

def packet (R : Input) := (entries R).flatMap packQ

theorem packet_bound (R : Input) (i j : Fin 8) :
    PaperInput.fits (packet R).length (R i j).1 ∧
    PaperInput.fits (packet R).length (R i j).2 := by
  have get (b : Bool) := qfits (packQ_bound (List.mem_of_getElem? (at_slot R i j b)))
  exact ⟨get false,get true⟩

def rawSize (L : ℕ) := 384*(L+1)

def portIndex : Address L → ℕ
  | (i,j,b,s,d) => (slot i j b).val*(3*(L+1))+s.val*(L+1)+d.val

theorem port_bound (a : Address L) : portIndex a < rawSize L := by
  rcases a with ⟨i,j,b,s,d⟩
  have h := Nat.mul_le_mul_right (3*(L+1)) (show (slot i j b).val+1 ≤ 128 from (slot i j b).isLt)
  have v := Nat.mul_le_mul_right (L+1) (show s.val+1 ≤ 3 from s.isLt)
  rw [add_mul,one_mul] at h v
  rw [portIndex,rawSize]
  omega

def ingress (b : List Bool) := unpack (b.length+1) 128 b

theorem ingress_eq (R : Input) :
    ingress (packet R) =
      ⟨(entries R).flatMap (spread ((packet R).length+1)),[],
        2*(packet R).length+128*(8*((packet R).length+1))⟩ := by
  have g := unpack_spec ((packet R).length+1) (entries R) [] (Nat.le_succ _)
  have h : (entries R).length = 128 := List.length_ofFn
  rw [h,List.append_nil] at g
  exact g

theorem ingress_size (R : Input) :
    (ingress (packet R)).value.length = rawSize (packet R).length := by
  rw [ingress_eq]
  simp only [stream_length,entries,List.length_ofFn,rawSize]
  ring

theorem ingress_read (R : Input) (a : Address (packet R).length) :
    (ingress (packet R)).value[portIndex a]? = some (ports R a) := by
  rcases a with ⟨i,j,b,s,d⟩
  rw [ingress_eq]
  exact stream_get (at_slot R i j b) s d

end SU8.Serial
