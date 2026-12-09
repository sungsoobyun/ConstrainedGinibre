module

public import ConstrainedGinibre.Stage5
public import ConstrainedGinibre.Stage6.Frozen.ConfigArea
public import ConstrainedGinibre.Stage6.Frozen.GinibreWeight
public import ConstrainedGinibre.Stage6.Frozen.AllIn

/-! Stage 6 v2. ginibrePartition. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def ginibrePartition (N : ℕ) (K : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ z in allIn N K, ENNReal.ofReal (ginibreWeight N z) ∂configArea N

end ConstrainedGinibre
end
