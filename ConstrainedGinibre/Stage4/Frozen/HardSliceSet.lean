module

public import ConstrainedGinibre.Stage4.Frozen.HardHeight

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def hardSliceSet (q : QParam) (s : Set ℝ) : Set (ℝ × ℝ) :=
  {v | v.1 ∈ s ∧ |v.2| < hardHeight q v.1}

end ConstrainedGinibre
end
