import SU8.SpinorCosts
import SU8.MagicAction

/-! The complete Cartan routine, from the input two-qubit
matrix to four local gates and three linked phases. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.CompiledCartan
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

open SU8.OrderedBasis SU8.Cartan SU8.Word SU8.Reconstruct SU8.Circuit
open scoped Kronecker
variable {W : M4} {d : Vec}
open SU8.QuaternionLift

structure Factors where
  la : Single
  lb : Single
  pa : Single
  pb : Single
  z : Triple

def Factors.data (v : Factors) := (v.la,v.lb,v.pa,v.pb,v.z)

instance factorCoordinates : Coordinates Factors where
  check F x := Ok F (fun d => (x d).data)
  substitute g h := h.pull g

def Factors.unit (v : Factors) :=
  v.la ∈ SU B ∧ v.lb ∈ SU B ∧ v.pa ∈ SU B ∧ v.pb ∈ SU B

def Factors.value (v : Factors) := (v.la ⊗ₖ v.lb) * coupling v.z * (v.pa ⊗ₖ v.pb)

def assemble (L R : Pair) (l : IsLocal L) (r : IsLocal R) (z : Triple) : Factors :=
  ⟨firstGate L l,secondGate L l,firstGate R r,secondGate R r,z⟩

theorem assembled {L R : Pair} (l : IsLocal L) (r : IsLocal R) (z : Triple) :
    (assemble L R l r z).unit ∧ (assemble L R l r z).value = L * coupling z * R := by
  refine ⟨⟨first_su l,second_su l,first_su r,second_su r⟩,?_⟩
  exact (congrArg₂ (· * ·) (congrArg (· * coupling z) (restore l)) (restore r)).symm

def factor (T : Pair) (a : T ∈ SU P) : Factors :=
  assemble _ _ (lift_rotation (left_rot (bell_special a)))
    (lift_rotation (right_rot (bell_special a))) (coordinates (toBell T) (bell_special a))

theorem factor_ok {T : Pair} (a : T ∈ SU P) :
    (factor T a).unit ∧ (factor T a).value = T := by
  have e := assembled (lift_rotation (left_rot (bell_special a)))
    (lift_rotation (right_rot (bell_special a))) (coordinates (toBell T) (bell_special a))
  exact ⟨e.1,e.2.trans (computed_factor a).symm⟩

theorem data_cost {D : Type} {F : Domain D} {f : D → Factors} (a : Ok F f) :
    Ok F (fun d => (f d).data) := a

theorem assemble_cost {L R : Samples → Pair} {z : Samples → Triple}
    (a : Ok live L) (b : Ok live R) (u : Ok live z)
    (l : ∀ d, IsLocal (L d)) (r : ∀ d, IsLocal (R d)) :
    Ok live (fun d => assemble (L d) (R d) (l d) (r d) (z d)) :=
  (first_cost a l).pair ((second_cost a l).pair ((first_cost b r).pair ((second_cost b r).pair u)))

theorem factor_cost {T : Samples → Pair} (a : Ok live T) (h : ∀ j, T j ∈ SU P) :
    Ok live (fun j => factor (T j) (h j)) := by
  have b := toBell_cost a
  have k (j : Samples) := bell_special (h j)
  exact assemble_cost (toPair_cost (leftO_cost b k)) (toPair_cost (rightO_cost b k))
    (coordinates_cost b k) (fun j => lift_rotation (left_rot (k j)))
    (fun j => lift_rotation (right_rot (k j)))

theorem value_cost {D : Type} {F : Domain D} {f : D → Factors} (a : Ok F f) :
    Ok F (fun d => (f d).value) := by
  have b := data_cost a
  have z := b.snd.snd.snd.snd
  exact ((b.fst.kron b.snd.fst).mul (central_cost (z.entry 0) (z.entry 1) (z.entry 2))).mul
    (b.snd.snd.fst.kron b.snd.snd.snd.fst)

end SU8.CompiledCartan
