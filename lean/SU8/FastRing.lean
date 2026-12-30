import SU8.FastIsolation

/-! The coefficient ring consists of integer families computed
in quasi-linear bit complexity and having linear bit length. A
single integral dependence relation over this ring specializes at
every input. -/
open Polynomial SU8.BitCost
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {r s t : Val S ℝ} {p : Val S ℤ[X]} {l k : S.Shape → ℕ}

def integers (S : Stage) : Subring (Val S ℤ) where
  carrier := {z | Z S z}
  add_mem' := fun h g => Z.add h g
  mul_mem' := fun h g => Z.mul h g
  neg_mem' := fun h => Z.neg h
  zero_mem' := Z.const S 0
  one_mem' := Z.const S 1

abbrev Integers (S : Stage) := ↥(integers S)
abbrev Values (S : Stage) := Val S ℝ

def evaluate (S : Stage) (i : S.Shape) (x : S.In i) : Integers S →+* ℤ where
  toFun z := z.val i x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def project (S : Stage) (i : S.Shape) (x : S.In i) : Values S →+* ℝ where
  toFun r := r i x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def castValues (S : Stage) : Integers S →+* Values S :=
  Pi.ringHom fun i => Pi.ringHom fun x => (Int.castRingHom ℝ).comp (evaluate S i x)

local instance alg (S : Stage) : Algebra (Integers S) (Values S) := (castValues S).toAlgebra

def Dependency (S : Stage) (r : Values S) := Scaled (Integers S) r

theorem cast_eval (S : Stage) (d : Integers S) (i : S.Shape) (x : S.In i) :
    algebraMap (Integers S) (Values S) d i x = (d.val i x:ℝ) := rfl

theorem coeff_eval (S : Stage) (d : Integers S) :
    Z S (fun i x => evaluate S i x d) := d.property

theorem nontrivial (e : Nonempty (Σ i, S.In i)) : Nontrivial (Values S) := by
  obtain ⟨⟨i,x⟩⟩ := e
  exact ⟨0,1,fun h => zero_ne_one (α:=ℝ) (congrArg (project S i x) h)⟩

theorem vacant (e : ¬Nonempty (Σ i, S.In i)) (r : Values S) : r = 0 :=
  funext fun i => funext fun x => False.elim (e ⟨i,x⟩)

theorem Dependency.cast (h : Z S z) : Dependency S (fun i x => (z i x:ℝ)) :=
  scaled_rational (Integers S) ⟨z,h⟩ 1 (by simp) (by rw [map_one,one_mul];rfl)

theorem Dependency.zero (S : Stage) : Dependency S 0 := by
  simpa using (Dependency.cast (Z.const S 0))

theorem Dependency.add (h : Dependency S r) (g : Dependency S s) :
    Dependency S (fun i x => r i x+s i x) := scaled_add h g

theorem Dependency.neg (h : Dependency S r) : Dependency S (fun i x => -r i x) :=
  scaled_neg h

theorem Dependency.mul (h : Dependency S r) (g : Dependency S s) :
    Dependency S (fun i x => r i x*s i x) := scaled_mul h g

theorem unit_eval {d : Integers S} (h : IsUnit (algebraMap (Integers S) (Values S) d))
    (i : S.Shape) (x : S.In i) : d.val i x ≠ 0 := by
  have e : (d.val i x:ℝ) ≠ 0 := (h.map (project S i x)).ne_zero
  exact_mod_cast e

theorem unit_of {d : Integers S} (h : ∀ i x, d.val i x ≠ 0) :
    IsUnit (algebraMap (Integers S) (Values S) d) := by
  rw [isUnit_iff_exists_inv]
  refine ⟨fun i x => (d.val i x:ℝ)⁻¹,?_⟩
  funext i x
  exact mul_inv_cancel₀ (by exact_mod_cast h i x : (d.val i x:ℝ) ≠ 0)

end SU8.Circuit
