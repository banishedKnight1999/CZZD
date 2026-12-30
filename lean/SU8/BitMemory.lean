import SU8.RawMatrix

/-! The first two addresses store constants. The rounded-input circuit reads the
next block. Computed bits follow in clock order. -/
open SU8.Net SU8.Generator
namespace SU8.Serial
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {L p k n w : ℕ}
variable {r : List Bool} {u : Address L → Bool}
def base (L : ℕ) := rawSize L + 2

def address : Pin (Address L) → ℕ
  | .lit b => b.toNat
  | .port a => portIndex a + 2
  | .loc j => base L + j

theorem address_lt {a : Pin (Address L)} (v : a.ok n) :
    address a < base L+n := by
  cases a with
  | lit b => cases b <;> simp [address,base];omega
  | port a => rw [address,base];have := port_bound a;omega
  | loc j => exact Nat.add_lt_add_left v _

def memory (r : List Bool) (t : Array Bool) := (false :: true :: r).toArray ++ t

def peek (s : Array Bool) (a : ℕ) := s[a]?.getD false

structure Supplies (r : List Bool) (u : Address L → Bool) : Prop where
  size : r.length = rawSize L
  get : ∀ a, r[portIndex a]? = some (u a)

theorem packet_supplies (R : Reply.Input) :
    Supplies (ingress (packet R)).value (L:=(packet R).length) (ports R) :=
  ⟨ingress_size R, ingress_read R⟩

theorem Supplies.length (h : Supplies r u) : (false :: true :: r).toArray.size = base L := by
  simp [h.size,base]

theorem Supplies.lookup (h : Supplies r u) (s : Array Bool) (a : Pin (Address L)) :
    peek (memory r s) (address a) = a.read u s := by
  rw [peek,memory]
  cases a with
  | lit b =>
    rw [address,Array.getElem?_append_left (by rw [h.length,base];cases b <;> simp),
      List.getElem?_toArray]
    cases b <;> rfl
  | port a =>
    rw [address,Array.getElem?_append_left (by rw [h.length,base];have := port_bound a;omega),
      List.getElem?_toArray,List.getElem?_cons_succ,List.getElem?_cons_succ,h.get]
    rfl
  | loc j =>
    rw [address,Array.getElem?_append_right (by rw [h.length];omega),h.length,
      Nat.add_sub_cancel_left]
    rfl

end SU8.Serial
