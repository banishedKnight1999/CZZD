import SU8.DirectCodec
import SU8.DirectVerifier

/-! The checker reads the precision, rejects malformed words, recovers all
coordinates and compares the exact certificate numerator. It accepts no extra
suffix. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Encoding
open SU8.Proxy (G emb)
open scoped Kronecker ComplexConjugate
namespace SU8.IntegerVerifier
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {p n m j k : ℕ} {α β : Type}
open SU8.Reply SU8.WireFormat

def atPrecision (p : ℕ) : Option Message → Option (Code p)
  | none => none
  | some ⟨j,w⟩ => if h : j = p then some (h ▸ w) else none

def decodeAt (p : ℕ) (a : List Bool) : Option (Code p) :=
  if a.length = size p ∧ (parseLeader a).1 = p then
    atPrecision p (parse a)
  else none

theorem decodeAt_write (hp : 1 ≤ p) (w : Code p) :
    decodeAt p (write w) = some w := by
  have h : read (write w) = (some ⟨p,w⟩,[]) := by
    simpa only [List.append_nil] using read_write hp w []
  have d : (parseLeader (write w)).1 = p := by
    rw [write,read_leader hp]
  rw [decodeAt,if_pos ⟨write_length w,d⟩,parse_eq,h]
  simp [atPrecision]

def agrees (R : Input) (a b : List Bool) (w : Code p) :=
  let v := computed R w
  decide (a = serialize w ∧ b.length = 44 ∧ unsigned b = v ∧ 1000*v < 263*2^44)

def accept (p : ℕ) (R : Input) (a b : List Bool) : Bool :=
  match decodeAt p a with
  | none => false
  | some w => agrees R a b w

theorem accept_iff (hp : 1 ≤ p) (R : Input) (a b : List Bool) :
    accept p R a b = true ↔
    ∃ w : Code p, a = write w ∧ b.length = 44 ∧
      unsigned b = computed R w ∧ 1000*computed R w < 263*2^44 := by
  constructor
  · rw [accept]
    split
    · simp
    next w _ =>
      intro h
      rw [agrees,serialize_eq] at h
      exact ⟨w,of_decide_eq_true h⟩
  rintro ⟨w,rfl,h,j,k⟩
  rw [accept,decodeAt_write hp]
  simp only [agrees,serialize_eq]
  exact decide_eq_true ⟨trivial,h,j,k⟩

end SU8.IntegerVerifier
