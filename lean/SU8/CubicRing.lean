import SU8.CubicSylvester

/-! The multiplication ring of c³ = p₀+p₁ c+p₂ c². The base
can be any commutative ring, including F₁₀₀₉[z]/(z^655). -/
open Matrix Finset
noncomputable section
namespace SU8.CubicRing
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

abbrev V (R : Type) := Fin 3 → R

@[ext] structure Elem {R : Type} (p : V R) where
  a : R
  b : R
  c : R

variable {R S : Type} [CommRing R] [CommRing S]
variable {p : V R}

def gen (p : V R) : Elem p := ⟨0,1,0⟩
def constant (p : V R) (a : R) : Elem p := ⟨a,0,0⟩

instance : Zero (Elem p) := ⟨constant p 0⟩
instance : One (Elem p) := ⟨constant p 1⟩
instance : Add (Elem p) := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩⟩
instance : Neg (Elem p) := ⟨fun x => ⟨-x.a,-x.b,-x.c⟩⟩

def product (x y : Elem p) : Elem p :=
  let u := x.c*y.c
  let v := x.b*y.c+x.c*y.b+p 2*u
  ⟨x.a*y.a+p 0*v,x.a*y.b+x.b*y.a+p 0*u+p 1*v,x.a*y.c+x.b*y.b+x.c*y.a+p 1*u+p 2*v⟩

instance : Mul (Elem p) := ⟨product⟩

@[simp] theorem zero_a : (0:Elem p).a = 0 := rfl
@[simp] theorem one_a : (1:Elem p).a = 1 := rfl
@[simp] theorem gen_a (p : V R) : (gen p).a = 0 := rfl
@[simp] theorem add_a (x y : Elem p) : (x+y).a = x.a+y.a := rfl
@[simp] theorem neg_a (x : Elem p) : (-x).a = -x.a := rfl
@[simp] theorem mul_a (x y : Elem p) : (x*y).a =
    x.a*y.a+p 0*(x.b*y.c+x.c*y.b+p 2*(x.c*y.c)) := rfl

@[simp] theorem zero_b : (0:Elem p).b = 0 := rfl
@[simp] theorem one_b : (1:Elem p).b = 0 := rfl
@[simp] theorem gen_b (p : V R) : (gen p).b = 1 := rfl
@[simp] theorem add_b (x y : Elem p) : (x+y).b = x.b+y.b := rfl
@[simp] theorem neg_b (x : Elem p) : (-x).b = -x.b := rfl
@[simp] theorem mul_b (x y : Elem p) : (x*y).b =
    x.a*y.b+x.b*y.a+p 0*(x.c*y.c)+p 1*(x.b*y.c+x.c*y.b+p 2*(x.c*y.c)) := rfl

@[simp] theorem zero_c : (0:Elem p).c = 0 := rfl
@[simp] theorem one_c : (1:Elem p).c = 0 := rfl
@[simp] theorem gen_c (p : V R) : (gen p).c = 0 := rfl
@[simp] theorem add_c (x y : Elem p) : (x+y).c = x.c+y.c := rfl
@[simp] theorem neg_c (x : Elem p) : (-x).c = -x.c := rfl
@[simp] theorem mul_c (x y : Elem p) : (x*y).c =
    x.a*y.c+x.b*y.b+x.c*y.a+p 1*(x.c*y.c)+p 2*(x.b*y.c+x.c*y.b+p 2*(x.c*y.c)) := rfl

instance : CommRing (Elem p) where
  natCast := fun n => constant p n
  natCast_zero := by rw [Nat.cast_zero];rfl
  natCast_succ := by intro n;ext <;> simp [constant]
  intCast := fun n => constant p n
  intCast_ofNat := by intro n;change constant p ((↑n:ℤ):R) = constant p (n:R);rw [Int.cast_natCast]
  intCast_negSucc := by
    intro n
    change constant p ((Int.negSucc n):R) = -constant p ((n+1:ℕ):R)
    ext <;> simp [constant]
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

def emb (p : V R) : R →+* Elem p where
  toFun := constant p
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by ext <;> simp [constant]
  map_mul' x y := by ext <;> simp [constant]

@[simp] theorem emb_a (p : V R) (x : R) : (emb p x).a = x := rfl
@[simp] theorem emb_b (p : V R) (x : R) : (emb p x).b = 0 := rfl
@[simp] theorem emb_c (p : V R) (x : R) : (emb p x).c = 0 := rfl

def vec (x : Elem p) : V R := ![x.a,x.b,x.c]

theorem shift (x : Elem p) :
    vec (x*gen p) = ![p 0*x.c,x.a+p 1*x.c,x.b+p 2*x.c] := by
  funext j
  fin_cases j <;> simp [vec]

def coord (p : V R) (i : Fin 3) : Elem p →+ R where
  toFun x := vec x i
  map_zero' := by fin_cases i <;> simp [vec]
  map_add' x y := by fin_cases i <;> simp [vec]

theorem coord_emb (x : Elem p) (v : R) (i : Fin 3) :
    coord p i (emb p v*x) = v*vec x i := by
  change vec _ i = _
  fin_cases i <;> simp [vec]

def table (x : Elem p) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => vec (x * gen p ^ j.val) i

def norm (x : Elem p) := (table x).det

end SU8.CubicRing
