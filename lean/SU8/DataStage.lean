import SU8.KeptWords
import SU8.ComputedDisks

/-! The second stage has only the precision and the saved grid.
All arithmetic after the first pass is charged at p bits times a
fixed constant. Even L is absent from the input alphabet values. -/
open SU8.BitNetwork SU8.Reply SU8.ProxyProgram
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.Circuit
set_option maxHeartbeats 1350000
set_option maxRecDepth 10000

def problem8 : Stage where
  Shape := Sizes
  In := Sample
  bits i := i.2.val
  pos i := i.2.property
  base := stored
  Key := Net.InputKey
  read i x := kept i.2.val x.val

def prec : problem8.Shape → ℕ := fun i => i.2.val
def sourceIn : Val problem8 Input := fun _ x => x.val

theorem prec_linear : Linear problem8 prec := Linear.bits _

theorem kept_number (q : Net.InputKey) :
    N problem8 (fun i x => kept i.2.val x.val q) := by
  have h : FitsLinear problem8 (fun i x => kept i.2.val x.val q) :=
    ⟨47,by decide,fun i x => kept_small i x q⟩
  refine ⟨h,Can.free ?_,Uniform.reader q h (fun _ _ => rfl)⟩
  exact fun _ _ e => Or.inl ⟨q,e⟩

theorem kept_integer (i j : Fin 8) (b : Bool) :
    Z problem8 (fun k x => savedAt k.2.val x.val i j b) :=
  ⟨kept_number (.entry i j b 0),kept_number (.entry i j b 1)⟩

theorem grid_reads : Reads problem8 prec sourceIn :=
  ⟨fun j k => ⟨kept_integer j k false,kept_integer j k true⟩⟩

theorem raw_vector (j : Index) :
    Z problem8 (fun i x => ProxyProgram.vector (prec i) (sourceIn i x) j) :=
  grid_reads.vector prec_linear j

theorem after_rounding {r : Banks problem8} (v : Can problem8 r) : Can original r := by
  obtain ⟨f,⟨A,e,g⟩,h⟩ := v
  apply first_pass.then_run (f:=BitCost.fast A e) ⟨A,e,fun _ _ => le_rfl⟩
  intro i s j
  obtain ⟨t,u,w⟩ := h i s j
  exact ⟨t,u.pad ((g _ (problem8.pos i)).trans
    (BitCost.fast_mono A e (Nat.le_add_left _ _))),w⟩

end SU8.Circuit
