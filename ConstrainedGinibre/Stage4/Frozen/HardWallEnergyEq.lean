module

public import ConstrainedGinibre.Stage4.Proofs.Comparison

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem hardWallEnergy_eq (a : ℝ) (ν : ProbabilityMeasure ℂ) :
    ((ν : Measure ℂ) (hardHalfPlane a)ᶜ = 0 ↔ (ν : Measure ℂ).support ⊆ hardHalfPlane a) ∧
    hardWallEnergy a (ν : Measure ℂ) = if (ν : Measure ℂ) (hardHalfPlane a)ᶜ = 0
      then quadraticWeightedEnergy 0 (ν : Measure ℂ) else ⊤ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Comparison.hardWallEnergy_eq a ν
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
