import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! Coefficient arithmetic for the three relations i² = -1,
w² = W and ρ² = q. No irreducibility or nonzero assumption is needed. -/
noncomputable section
namespace SU8.Radical

@[ext] structure Pair {R : Type} (q : R) where
  a : R
  b : R

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {q : R} {r : S} {t : T}

def root (q : R) : Pair q := ⟨0,1⟩

instance : Zero (Pair q) := ⟨⟨0,0⟩⟩
instance : One (Pair q) := ⟨⟨1,0⟩⟩
instance : Add (Pair q) := ⟨fun x y => ⟨x.a+y.a,x.b+y.b⟩⟩
instance : Neg (Pair q) := ⟨fun x => ⟨-x.a,-x.b⟩⟩
instance : Mul (Pair q) := ⟨fun x y =>
  ⟨x.a*y.a+q*(x.b*y.b),x.a*y.b+x.b*y.a⟩⟩

@[simp] theorem zero_a : (0 : Pair q).a = 0 := rfl
@[simp] theorem zero_b : (0 : Pair q).b = 0 := rfl
@[simp] theorem one_a : (1 : Pair q).a = 1 := rfl
@[simp] theorem one_b : (1 : Pair q).b = 0 := rfl
@[simp] theorem add_a (x y : Pair q) : (x+y).a = x.a+y.a := rfl
@[simp] theorem add_b (x y : Pair q) : (x+y).b = x.b+y.b := rfl
@[simp] theorem neg_a (x : Pair q) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : Pair q) : (-x).b = -x.b := rfl
@[simp] theorem mul_a (x y : Pair q) : (x*y).a = x.a*y.a+q*(x.b*y.b) := rfl
@[simp] theorem mul_b (x y : Pair q) : (x*y).b = x.a*y.b+x.b*y.a := rfl

def castR (q : R) (v : R) : Pair q := ⟨v,0⟩

instance : CommRing (Pair q) where
  natCast := fun n => castR q n
  natCast_zero := by rw [Nat.cast_zero];rfl
  natCast_succ := by intro n;ext <;> simp [castR]
  intCast := fun n => castR q n
  intCast_ofNat := by intro n;change castR q ((↑n:ℤ):R) = castR q (n:R);rw [Int.cast_natCast]
  intCast_negSucc := by
    intro n
    change castR q ((Int.negSucc n):R) = -castR q ((n+1:ℕ):R)
    ext <;> simp [castR]
  add_assoc x y z := by ext <;> simp [add_assoc]
  add_comm x y := by ext <;> simp [add_comm]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  neg_add_cancel x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp <;> ring
  mul_comm x y := by ext <;> simp <;> ring
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring

@[simp] theorem sub_a (x y : Pair q) : (x-y).a = x.a-y.a := by simp [sub_eq_add_neg]
@[simp] theorem sub_b (x y : Pair q) : (x-y).b = x.b-y.b := by simp [sub_eq_add_neg]

def base (q : R) : R →+* Pair q where
  toFun x := ⟨x,0⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' x y := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp] theorem base_a (q : R) (x : R) : (base q x).a = x := rfl
@[simp] theorem base_b (q : R) (x : R) : (base q x).b = 0 := rfl
@[simp] theorem root_a (q : R) : (root q).a = 0 := rfl
@[simp] theorem root_b (q : R) : (root q).b = 1 := rfl
@[simp] theorem root_sq (q : R) : root q ^ 2 = base q q := by ext <;> simp [sq]

theorem expand (v : Pair q) : base q v.a + root q * base q v.b = v := by
  ext <;> simp

def lift (φ : R →+* S) (x : S) (h : x^2 = φ q) : Pair q →+* S where
  toFun v := φ v.a + x * φ v.b
  map_zero' := by simp
  map_one' := by simp
  map_add' v w := by simp; ring
  map_mul' v w := by simp [← h]; ring

@[simp] theorem lift_apply (φ : R →+* S) (x : S) (h : x^2 = φ q) (v : Pair q) :
    lift φ x h v = φ v.a + x * φ v.b := rfl

def change (φ : R →+* S) (h : φ q = r) : Pair q →+* Pair r where
  toFun v := ⟨φ v.a,φ v.b⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' v w := by ext <;> simp
  map_mul' v w := by ext <;> simp [h]

@[simp] theorem change_a (φ : R →+* S) (h : φ q = r) (v : Pair q) :
    (change φ h v).a = φ v.a := rfl
@[simp] theorem change_b (φ : R →+* S) (h : φ q = r) (v : Pair q) :
    (change φ h v).b = φ v.b := rfl

@[simp] theorem change_base (φ : R →+* S) (h : φ q = r) (v : R) :
    change φ h (base q v) = base r (φ v) := by ext <;> simp

@[simp] theorem change_root (φ : R →+* S) (h : φ q = r) :
    change φ h (root q) = root r := by ext <;> simp

theorem change_comp (φ : R →+* S) (h : φ q = r) (ψ : S →+* T) (k : ψ r = t) :
    (change ψ k).comp (change φ h) = change (ψ.comp φ) (by rw [RingHom.comp_apply,h,k]) := rfl

end SU8.Radical
