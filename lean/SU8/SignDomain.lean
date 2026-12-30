import SU8.LocalSigns

/-! Families of real quantities closed under arithmetic,
exact signs and conditional selection. The domain can include real
variables in addition to the binary input. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical

structure Domain (D : Type) where
  run : (D → ℝ) → Prop
  zero : run (fun _ => 0)
  one : run (fun _ => 1)
  add : ∀ {u v}, run u → run v → run (fun d => u d+v d)
  neg : ∀ {u}, run u → run (fun d => -u d)
  mul : ∀ {u v}, run u → run v → run (fun d => u d*v d)
  inv : ∀ {u}, run u → run (fun d => (u d)⁻¹)
  sign : ∀ {u}, run u → run (fun d => sgn (u d))

variable {D H : Type} {F : Domain D} {f g h : D → ℝ} {u v : D → Prop}

def Reg (F : Domain D) (f : D → ℝ) := F.run f
def bit (a : Prop) : ℝ := if a then 1 else 0
def Test (F : Domain D) (u : D → Prop) := Reg F (fun d => bit (u d))

theorem Reg.congr (a : Reg F f) (b : ∀ d, f d = g d) : Reg F g := funext b ▸ a

theorem Reg.zero (F : Domain D) : Reg F (fun _ => 0) := F.zero
theorem Reg.one (F : Domain D) : Reg F (fun _ => 1) := F.one
theorem Reg.add (a : Reg F f) (b : Reg F g) : Reg F (fun d => f d+g d) := F.add a b
theorem Reg.neg (a : Reg F f) : Reg F (fun d => -f d) := F.neg a
theorem Reg.sub (a : Reg F f) (b : Reg F g) : Reg F (fun d => f d-g d) :=
  (a.add b.neg).congr fun _ => (sub_eq_add_neg _ _).symm
theorem Reg.mul (a : Reg F f) (b : Reg F g) : Reg F (fun d => f d*g d) := F.mul a b
theorem Reg.inv (a : Reg F f) : Reg F (fun d => (f d)⁻¹) := F.inv a
theorem Reg.div (a : Reg F f) (b : Reg F g) : Reg F (fun d => f d/g d) :=
  (a.mul b.inv).congr fun _ => (div_eq_mul_inv _ _).symm
theorem Reg.sign (a : Reg F f) : Reg F (fun d => sgn (f d)) := F.sign a

theorem Reg.nat (F : Domain D) (n : ℕ) : Reg F (fun _ => (n:ℝ)) := by
  induction n with
  | zero => simpa using Reg.zero F
  | succ n ih => simpa using ih.add (Reg.one F)

theorem Reg.two (F : Domain D) : Reg F (fun _ => 2) := by simpa using Reg.nat F 2

theorem Reg.pow (a : Reg F f) (n : ℕ) : Reg F (fun d => f d^n) := by
  induction n with
  | zero => simpa using Reg.one F
  | succ n ih => simpa only [pow_succ] using ih.mul a

theorem Reg.sum (s : Finset H) {w : H → D → ℝ} (a : ∀ j ∈ s, Reg F (w j)) :
    Reg F (fun d => ∑ j ∈ s, w j d) := by
  induction s using Finset.induction_on with
  | empty => simpa using Reg.zero F
  | @insert j s e ih =>
    simp only [Finset.sum_insert e]
    exact (a j (by simp)).add (ih fun k hk => a k (Finset.mem_insert_of_mem hk))

theorem Reg.prod (s : Finset H) {w : H → D → ℝ} (a : ∀ j ∈ s, Reg F (w j)) :
    Reg F (fun d => ∏ j ∈ s, w j d) := by
  induction s using Finset.induction_on with
  | empty => simpa using Reg.one F
  | @insert j s e ih =>
    simp only [Finset.prod_insert e]
    exact (a j (by simp)).mul (ih fun k hk => a k (Finset.mem_insert_of_mem hk))

theorem Test.asReal (a : Test F u) : Reg F (fun d => bit (u d)) := a

theorem Reg.branch [∀ d, Decidable (u d)] (e : Test F u) (a : Reg F f) (b : Reg F g) :
    Reg F (fun d => if u d then f d else g d) := by
  apply ((e.asReal.mul a).add (((Reg.one F).sub e.asReal).mul b)).congr
  intro d;by_cases t : u d <;> simp [bit,t]

theorem Test.congr (a : Test F u) (b : ∀ d, u d ↔ v d) : Test F v :=
  (funext fun d => propext (b d) : u = v) ▸ a

theorem Reg.nonzero (a : Reg F f) : Test F (fun d => f d ≠ 0) := by
  apply (a.mul a.inv).congr
  intro d;by_cases b : f d = 0 <;> simp [bit,b]

theorem Reg.positive (a : Reg F f) : Test F (fun d => 0 < f d) := by
  apply ((a.sign.add a.nonzero.asReal).div (Reg.two F)).congr
  intro d
  rcases lt_trichotomy (f d) 0 with b|b|b
  · norm_num [bit,SignTable.neg b,b.ne,not_lt.mpr b.le]
  · norm_num [bit,b]
  · norm_num [bit,pos b,b,b.ne']

end SU8.SignTable
