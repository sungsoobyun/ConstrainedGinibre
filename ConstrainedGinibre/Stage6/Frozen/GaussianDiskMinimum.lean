module

public import ConstrainedGinibre.Stage6.Proofs.DiskMinimum

/-! Stage 6 v2. gaussian_disk_minimum. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.gaussian_disk_minimum (frostman : QuadraticFrostmanPrinciple) :
    IsProbabilityMeasure circularLaw ∧ (quadraticWeightedEnergy 0 circularLaw : EReal) = ((3/4 : ℝ) : EReal) ∧
    (gaussianMinimum univ : EReal) = ((3/4 : ℝ) : EReal) ∧
    ∀ ν : ProbabilityMeasure ℂ, quadraticWeightedEnergy 0 circularLaw ≤ quadraticWeightedEnergy 0 (ν : Measure ℂ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage6.Proofs.DiskMinimum.gaussian_disk_minimum frostman
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
