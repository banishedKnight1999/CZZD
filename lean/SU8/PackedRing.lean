import SU8.PackedPolynomial

/-! A concrete quotient ring. Equality of codes implies equality
of all coefficients through degree 654. Multiplication is truncated
after carrying out the product using exact natural arithmetic. -/
open Polynomial SU8.Residue
noncomputable section
namespace SU8.PackedLane
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

@[ext] structure Word where
  value : ℕ
  valid : ∃ p : K[X], encode size p = value

def store (p : K[X]) : Word := ⟨encode size p,p,rfl⟩
def constant (x : K) : Word := ⟨x.val,C x,encode_C x⟩
def variableZ : Word := ⟨base,X,encode_X⟩

theorem surj : Function.Surjective store := by
  intro x
  obtain ⟨p,h⟩ := x.valid
  exact ⟨p,Word.ext h⟩

def normalize (x : ℕ) := (x &&& (2^(96*size)-1)) - 1009*quot size x

theorem normalize_eq (x : ℕ) : normalize x = reduce size x := by
  have eq (n : ℕ) : (x &&& (2^(96*n)-1)) = x % base^n := by
    rw [Nat.and_two_pow_sub_one_eq_mod,pow_mul,base]
  exact congrArg (fun a => a - 1009*quot size x) (eq size)

theorem repeat_reduced (p : K[X]) : reduce size (encode size p) = encode size p := by
  have e : encode size 0 = 0 := by simp [encode]
  simpa only [e,add_zero] using encode_add p 0

def sumCode (a b : ℕ) := if a = 0 then b else if b = 0 then a else normalize (a+b)

def prodCode (a b : ℕ) :=
  if a = 0 then 0 else if b = 0 then 0 else
  if a = 1 then b else if b = 1 then a else normalize (a*b)

theorem sumCode_ok (p q : K[X]) :
    sumCode (encode size p) (encode size q) = encode size (p+q) := by
  rw [← encode_add,sumCode]
  split
  next h => rw [h,zero_add,repeat_reduced]
  split
  next h => rw [h,add_zero,repeat_reduced]
  exact normalize_eq _

theorem prodCode_ok (p q : K[X]) :
    prodCode (encode size p) (encode size q) = encode size (p*q) := by
  have e : reduce size 0 = 0 := by decide +kernel
  rw [← encode_mul,prodCode]
  split
  next h => rw [h,zero_mul,e]
  split
  next h => rw [h,mul_zero,e]
  split
  next h => rw [h,one_mul,repeat_reduced]
  split
  next h => rw [h,mul_one,repeat_reduced]
  exact normalize_eq _

attribute [local irreducible] encode sumCode prodCode

instance : Zero Word := ⟨constant 0⟩
instance : One Word := ⟨constant 1⟩
instance : Add Word := ⟨fun a b => ⟨sumCode a.value b.value,by
  obtain ⟨p,hp⟩ := a.valid
  obtain ⟨q,hq⟩ := b.valid
  exact ⟨p+q,by rw [← hp,← hq,sumCode_ok]⟩⟩⟩
instance : Mul Word := ⟨fun a b => ⟨prodCode a.value b.value,by
  obtain ⟨p,hp⟩ := a.valid
  obtain ⟨q,hq⟩ := b.valid
  exact ⟨p*q,by rw [← hp,← hq,prodCode_ok]⟩⟩⟩
instance : Neg Word := ⟨fun a => constant (-1)*a⟩

theorem store_C (x : K) : store (C x) = constant x := Word.ext (encode_C x)
theorem store_zero : store 0 = 0 := (congrArg store (map_zero C).symm).trans (store_C 0)
theorem store_one : store 1 = 1 := (congrArg store (map_one C).symm).trans (store_C 1)
theorem add_value (x y : Word) : (x+y).value = sumCode x.value y.value := rfl
theorem mul_value (x y : Word) : (x*y).value = prodCode x.value y.value := rfl

theorem store_add (x y : K[X]) : store (x+y) = store x + store y :=
  Word.ext ((sumCode_ok x y).symm.trans (add_value (store x) (store y)).symm)
theorem store_mul (x y : K[X]) : store (x*y) = store x * store y :=
  Word.ext ((prodCode_ok x y).symm.trans (mul_value (store x) (store y)).symm)
theorem store_neg (x : K[X]) : store (-x) = -store x := by
  change _ = constant (-1)*store x
  rw [← store_C,← store_mul,map_neg,map_one,neg_one_mul]

instance : CommRing Word where
  natCast := fun n => constant n
  natCast_zero := by change constant (↑(0:ℕ)) = constant 0;rw [Nat.cast_zero]
  natCast_succ := by
    intro n
    change constant (↑(n+1)) = constant n + constant 1
    rw [← store_C,← store_C,← store_C,← store_add,Nat.cast_succ,map_add]
  intCast := fun n => constant n
  intCast_ofNat := by
    intro n
    change constant ((n:ℤ):K) = constant (n:K)
    rw [Int.cast_natCast]
  intCast_negSucc := by
    intro n
    change constant ((Int.negSucc n):K) = -constant ((n+1:ℕ):K)
    rw [Int.cast_negSucc,← store_C,← store_C,← store_neg,map_neg,Nat.cast_succ]
  add_assoc := by
    rintro x y z
    obtain ⟨a,rfl⟩ := surj x
    obtain ⟨b,rfl⟩ := surj y
    obtain ⟨c,rfl⟩ := surj z
    simp only [← store_add,add_assoc]
  add_comm := by
    intro x y
    obtain ⟨a,rfl⟩ := surj x
    obtain ⟨b,rfl⟩ := surj y
    rw [← store_add,← store_add,add_comm]
  zero_add := by intro x;obtain ⟨a,rfl⟩ := surj x;rw [← store_zero,← store_add,zero_add]
  add_zero := by intro x;obtain ⟨a,rfl⟩ := surj x;rw [← store_zero,← store_add,add_zero]
  neg_add_cancel := by
    intro x
    obtain ⟨a,rfl⟩ := surj x
    rw [← store_neg,← store_add,neg_add_cancel,store_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_mul := by intro x;obtain ⟨a,rfl⟩ := surj x;rw [← store_zero,← store_mul,zero_mul]
  mul_zero := by intro x;obtain ⟨a,rfl⟩ := surj x;rw [← store_zero,← store_mul,mul_zero]
  one_mul := by intro x;obtain ⟨a,rfl⟩ := surj x;rw [← store_one,← store_mul,one_mul]
  mul_one := by intro x;obtain ⟨a,rfl⟩ := surj x;rw [← store_one,← store_mul,mul_one]
  mul_assoc := by
    intro x y z
    obtain ⟨a,rfl⟩ := surj x
    obtain ⟨b,rfl⟩ := surj y
    obtain ⟨c,rfl⟩ := surj z
    simp only [← store_mul,mul_assoc]
  mul_comm := by
    intro x y
    obtain ⟨a,rfl⟩ := surj x
    obtain ⟨b,rfl⟩ := surj y
    rw [← store_mul,← store_mul,mul_comm]
  left_distrib := by
    intro x y z
    obtain ⟨a,rfl⟩ := surj x
    obtain ⟨b,rfl⟩ := surj y
    obtain ⟨c,rfl⟩ := surj z
    simp only [← store_mul,← store_add,mul_add]
  right_distrib := by
    intro x y z
    obtain ⟨a,rfl⟩ := surj x
    obtain ⟨b,rfl⟩ := surj y
    obtain ⟨c,rfl⟩ := surj z
    simp only [← store_mul,← store_add,add_mul]

def save : K[X] →+* Word :=
  { toFun := store, map_zero' := store_zero, map_one' := store_one,
    map_mul' := store_mul, map_add' := store_add }

def field : K →+* Word := save.comp C

theorem field_value (x : K) : field x = constant x := store_C x
theorem save_var : save X = variableZ := Word.ext encode_X

theorem unique {p q : K[X]} (hp : p.natDegree < size) (hq : q.natDegree < size)
    (h : save p = save q) : p = q := by
  ext i
  by_cases hi : i < size
  · exact agree (congrArg Word.value h) i hi
  rw [coeff_eq_zero_of_natDegree_lt (hp.trans_le (not_lt.mp hi)),
    coeff_eq_zero_of_natDegree_lt (hq.trans_le (not_lt.mp hi))]

end SU8.PackedLane
