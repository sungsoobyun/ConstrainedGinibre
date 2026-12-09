module

public import ConstrainedGinibre.Stage5

/-! Stage 6 v2. scaledLog. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def scaledLog (N : ℕ) (v : ℝ≥0∞) : ℝ := Real.log v.toReal / (N : ℝ) ^ 2

end ConstrainedGinibre
end
