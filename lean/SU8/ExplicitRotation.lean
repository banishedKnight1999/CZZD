import SU8.ColumnFrame

/-! Rotate the proxy in the two selected frames. Its
observable agrees with the original block formulas, including the
phase removal on the output frame. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open Matrix SU8.Selection SU8.Rotation SU8.Fiber SU8.ParamLine SU8.Global SU8.Marker

def frameX (d : Samples) := columnFrame (axis d)
def turnY (d : Samples) := half (slope d)
def frameY (d : Samples) := roll (turnY d)
def source8 (d : Samples) := TransferK.blocks (target d)
def bases (d : Samples) : Axes := (axis d,y (slope d))
def turned (d : Samples) := frameY d * source8 d * frameX d
def up (d : Samples) := H (source8 d) (bases d)
def down (d : Samples) := K (source8 d) (bases d)
def last (d : Samples) := J (source8 d) (bases d)

theorem source8_cost : Ok live source8 := target_cost.submatrix TransferK.idx TransferK.idx

theorem local_cost {a b c d : Samples → ℂ}
    (ha : Ok live a) (hb : Ok live b) (hc : Ok live c) (hd : Ok live d) :
    Ok live (fun j => localGate (a j) (b j) (c j) (d j)) := by
  have h := Ok.one live M4
  exact Ok.blocks (h.scale ha) (h.scale hb) (h.scale hc) (h.scale hd)

theorem frameX_cost : Ok live frameX :=
  local_cost upper_cost lower_cost.conj.neg lower_cost upper_cost.conj

theorem turnY_cost : Ok live turnY := by
  have g := live_sqrt ((Reg.one live).add (output_slope.pow 2))
  exact Ok.subtype (Ok.complex ((Reg.one live).div g) (output_slope.div g))

theorem frameY_cost : Ok live frameY :=
  local_cost turnY_cost.val.re.cx turnY_cost.val.im.cx turnY_cost.val.im.cx.neg turnY_cost.val.re.cx

theorem turned_cost : Ok live turned := (frameY_cost.mul source8_cost).mul frameX_cost

theorem turned_unit (d : Samples) : Un (turned d) :=
  ((roll_unit (turnY d)).mul (scales d).full).mul (column_ok (axis d)).1

theorem turned_obs (d : Samples) :
    obs (turned d) = fromBlocks (up d) (down d)ᴴ (down d) (last d) := by
  rw [up,down,last,← Rotation.blocks,invol]
  change _ = (outFrame (y (slope d)).val * source8 d) * bloch (axis d) *
    (outFrame (y (slope d)).val * source8 d)ᴴ
  rw [out_real,← (column_ok (axis d)).2]
  simp only [turned,frameX,frameY,turnY,obs,conjTranspose_mul,conjTranspose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.star_def,
    mul_comm (half (slope d)).val,Reconstruct.conj_unit,one_smul,Matrix.mul_assoc]

theorem observable_cost : Ok live (fun d => obs (turned d)) := by
  have h : Ok live (fun _ => (Fiber.Z : M8)) := by
    rw [local_Z]
    exact local_cost (Ok.one _ _) (Ok.zero _ _) (Ok.zero _ _) (Ok.one _ _).neg
  exact (turned_cost.mul h).mul turned_cost.adj

theorem up_cost : Ok live up := by
  apply (observable_cost.submatrix Sum.inl Sum.inl).congr
  intro d;rw [turned_obs];rfl

theorem down_cost : Ok live down := by
  apply (observable_cost.submatrix Sum.inr Sum.inl).congr
  intro d;rw [turned_obs];rfl

end SU8.CompilerRun
