import SU8.GridOutputs
import SU8.ComputedDisks
import SU8.PublicKeys

/-! Fixed-degree root isolation from signed coefficient bits.
The list has at most n entries. Its radius and the common scale of
the centres depend only on the public degree and input height. -/
open Polynomial SU8.BitNetwork SU8.BitCost SU8.RootIsolation
open SU8.IsolationDisk
noncomputable section
namespace SU8.Circuit
set_option maxHeartbeats 1100000

abbrev Resolution := {v : ℕ // 1 ≤ v} × ℕ
abbrev Inputs (n : ℕ) (i : Resolution) := {p : ℤ[X] // Data n i.1.val p}

def coefficients (n : ℕ) (i : Resolution) : Bank (Inputs n i) :=
  {f | ∃ j, j ≤ n ∧ f ∈ register (fun p : Inputs n i => (p.val.coeff j).toNat) ∪
    register (fun p : Inputs n i => (-(p.val.coeff j)).toNat)}

def problem (n : ℕ) : Stage where
  Shape := Resolution
  In := Inputs n
  bits i := i.1.val + i.2
  pos i := i.1.property.trans (Nat.le_add_right _ _)
  base := coefficients n
  Key := Bool ⊕ (Fin (n+1) × Bool)
  read i x k := match k with
    | .inl false => i.1.val
    | .inl true => i.2
    | .inr (j,false) => (x.val.coeff j.val).toNat
    | .inr (j,true) => (-(x.val.coeff j.val)).toNat

def polynomial (n : ℕ) : Val (problem n) ℤ[X] := fun _ x => x.val
def heightOf (n : ℕ) : (problem n).Shape → ℕ := fun i => i.1.val
def request (n : ℕ) : (problem n).Shape → ℕ := fun i => i.2

theorem height_linear (n : ℕ) : Linear (problem n) (heightOf n) :=
  Linear.read (Sum.inl false) (fun _ _ => rfl) (fun _ => Nat.le_add_right _ _)

theorem request_linear (n : ℕ) : Linear (problem n) (request n) :=
  Linear.read (Sum.inl true) (fun _ _ => rfl) (fun _ => Nat.le_add_left _ _)

theorem input_poly (n : ℕ) : Poly (problem n) (polynomial n) := by
  refine ⟨⟨n,fun _ x => x.property.degree.le⟩,fun j => ?_⟩
  by_cases e : j ≤ n
  · apply Z.of_build (height_linear n).pow
    · intro i x
      have h := x.property.small j
      change (x.val.coeff j).natAbs ≤ 2^i.1.val
      exact_mod_cast (show ((x.val.coeff j).natAbs:ℤ) ≤ 2^i.1.val by simpa using h)
    · apply Can.free
      exact fun _ _ h => Or.inl ⟨j,e,h⟩
    · exact fun w => Uniform.reader (Sum.inr (⟨j,Nat.lt_succ_of_le e⟩,false)) w (fun _ _ => rfl)
    · exact fun w => Uniform.reader (Sum.inr (⟨j,Nat.lt_succ_of_le e⟩,true)) w (fun _ _ => rfl)
  · apply (Z.const _ 0).congr
    intro i x
    exact (coeff_eq_zero_of_natDegree_lt (x.property.degree.trans_lt (lt_of_not_ge e))).symm

def results (n : ℕ) : Banks (problem n) :=
  output (problem n) (polynomial n) n (heightOf n) (request n) n

theorem isolation_cost (n : ℕ) (hn : 1 ≤ n) :
    ∃ A e, ∀ i : Resolution, ∃ t,
      Run (coefficients n i) (fast A e (i.1.val+i.2)) t ∧ Feeds t (results n i) ∧
      ∀ x : Inputs n i,
        Complete x.val (isolate n i.1.val x.val) (label x.val) ∧
        (initial n i.1.val x.val).length ≤ n := by
  have u : Can (problem n) (results n) :=
    (input_poly n).output (height_linear n) (request_linear n) n n
  obtain ⟨f,⟨A,e,w⟩,b⟩ := u
  refine ⟨A,e,fun i => ?_⟩
  obtain ⟨t,h,v⟩ := b i _ (Feeds.refl _)
  refine ⟨t,h.pad (w _ ((problem n).pos i)),v,fun x => ?_⟩
  have c := x.property.complete hn
  have l := (ExactTables.disk_count c x.property.nonzero).trans_eq x.property.degree
  exact ⟨c,by simpa only [RootIsolation.isolate,List.length_map] using l⟩

end SU8.Circuit
