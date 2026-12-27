import SU8.RightLayers
open Matrix SU8.Word SU8.Cartan
noncomputable section
namespace SU8.RightPlane
def Vec (v : Single) := vᴴ = v ∧ trace v = 0
def Axis (d : Single) := Vec d ∧ d.det = -1
end SU8.RightPlane
