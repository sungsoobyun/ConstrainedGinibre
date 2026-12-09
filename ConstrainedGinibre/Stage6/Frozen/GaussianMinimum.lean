module

public import ConstrainedGinibre.Stage5

/-! Stage 6 v2. gaussianMinimum. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def gaussianMinimum (K : Set ℂ) : ℝ≥0∞ :=
  ⨅ ν : ProbabilityMeasure ℂ, if (ν : Measure ℂ).support ⊆ K then quadraticWeightedEnergy 0 (ν : Measure ℂ) else ⊤

end ConstrainedGinibre
end
