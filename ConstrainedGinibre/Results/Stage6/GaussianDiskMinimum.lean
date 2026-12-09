module

public import ConstrainedGinibre.Stage6.Frozen.GaussianDiskMinimum
public import ConstrainedGinibre.ProofInputs.Providers

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem gaussian_disk_minimum  :
    IsProbabilityMeasure circularLaw ∧ (quadraticWeightedEnergy 0 circularLaw : EReal) = ((3/4 : ℝ) : EReal) ∧
    (gaussianMinimum univ : EReal) = ((3/4 : ℝ) : EReal) ∧
    ∀ ν : ProbabilityMeasure ℂ, quadraticWeightedEnergy 0 circularLaw ≤ quadraticWeightedEnergy 0 (ν : Measure ℂ) := by
  exact @ConstrainedGinibre.Conditional.gaussian_disk_minimum Stage10B.frostman

end ConstrainedGinibre
end
