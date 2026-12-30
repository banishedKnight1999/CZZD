import SU8.LocalSpinors

/-! Bound all coordinates from the tensor entries through
the fixed-axis and linked half-angle choices to the local pair. -/
open Matrix SU8.Fiber SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
namespace SU8.QuaternionLift
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.RealBasis SU8.Cartan SU8.MarkCartan SU8.Word SU8.Reconstruct
open scoped Kronecker
variable {x y z n u : V 3} {r : Rv} {L : R3}
variable {D : Type} {F : Domain D}

theorem quat_cost {a b c d : D → ℝ} (u : Reg F a) (v : Reg F b) (p : Reg F c) (q : Reg F d) :
    Ok F (fun j => quat (a j) (b j) (c j) (d j)) :=
  (u.cx.add (q.cx.mul (Ok.I F))).spin (p.cx.add (v.cx.mul (Ok.I F)))

theorem image_cost {T : D → Pair} {X : D → Single} (a : Ok F T) (u : Ok F X) :
    Ok F (fun j => image (T j) (X j)) := by
  have h := u.mul (CompiledCartan.y_cost F)
  apply Ok.mul _ (CompiledCartan.y_cost F)
  apply Ok.matrix
  intro i j
  exact Ok.sum Finset.univ (v:=fun (k : Word.P) d => T d (i,j) k * (X d*pauliY) k.1 k.2)
    fun k _ => (a.cell (i,j) k).mul (h.cell k.1 k.2)

theorem components_cost {X : D → Single} (a : Ok F X) :
    Ok F (fun j => components (X j)) := by
  apply Ok.array
  intro i
  fin_cases i
  · exact (a.cell 0 1).im.ok
  · exact (a.cell 0 1).re.ok
  exact (a.cell 0 0).im.ok

theorem imaginary_cost {T : D → Pair} (a : Ok F T) :
    Ok F (fun j => imaginaryAction (T j)) := by
  have e (i j : Fin 3) : Reg F (fun _ => (Pi.single i 1 : V 3) j) := by
    by_cases g : j=i
    · subst j;simpa using Reg.one F
    simpa [Pi.single_eq_of_ne g] using Reg.zero F
  apply Ok.matrix
  intro i j
  have b : Ok F (fun _ => imaginaryQ (Pi.single j 1)) :=
    quat_cost (Reg.zero F) (e j 0) (e j 1) (e j 2)
  exact (components_cost ((image_cost a (Ok.one F Single)).adj.mul (image_cost a b))).entry i

variable {T : Samples → Pair}

theorem fixedAxis_cost (a : Ok live T) (h : ∀ d, IsLocal (T d)) :
    Ok live (fun d => fixedAxis (T d) (h d)) :=
  axis_cost (imaginary_cost a) (fun d => fixed_exists (h d))

theorem spinPhase_cost (a : Ok live T) (h : ∀ d, IsLocal (T d)) :
    Ok live (fun d => spinPhase (T d) (h d)) := by
  have b := imaginary_cost a
  have c := fixedAxis_cost a h
  exact Ok.sqrtPhase (selectable problem8) (Ok.subtype
    ((cos_cost b c).cx.sub ((sin_cost b c).cx.mul (Ok.I live))))

theorem second_cost (a : Ok live T) (h : ∀ d, IsLocal (T d)) :
    Ok live (fun d => secondGate (T d) (h d)) := by
  have b := (spinPhase_cost a h).val
  have e (i : Fin 3) := b.im.mul ((fixedAxis_cost a h).entry i).real
  exact quat_cost b.re (e 0) (e 1) (e 2)

theorem first_cost (a : Ok live T) (h : ∀ d, IsLocal (T d)) :
    Ok live (fun d => firstGate (T d) (h d)) :=
  (image_cost a (Ok.one live Single)).mul (second_cost a h)

end SU8.QuaternionLift
