module

public import ConstrainedGinibre.Stage3.Frozen.NormalisedArea

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def densityMeasure (ρ : ℂ → ℝ≥0) : Measure ℂ :=
  normalisedArea.withDensity (fun z => (ρ z : ℝ≥0∞))

end ConstrainedGinibre
end
