module

public import ConstrainedGinibre.Frozen.Angle
public import ConstrainedGinibre.Frozen.QParam
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Approved stage 1 definition `qAngle`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

def qAngle (q : QParam) : Angle :=
  ⟨Real.arccos q, Real.arccos_nonneg _, Real.arccos_le_pi _⟩

end ConstrainedGinibre
end
