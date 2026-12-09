module

public import ConstrainedGinibre.Stage4.Proofs.Comparison

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem gaussian_regularised_comparison (p : MixedWall) (μ ν : ProbabilityMeasure ℂ)
    (hν : (ν : Measure ℂ) (hardHalfPlane (p.wall : ℝ))ᶜ = 0) :
    quadraticWeightedEnergy 0 (μ : Measure ℂ) ≤
      quadraticWeightedEnergy (wallPenalty p.time p.wall) (μ : Measure ℂ) ∧
    quadraticWeightedEnergy (wallPenalty p.time p.wall) (ν : Measure ℂ) =
      hardWallEnergy p.wall (ν : Measure ℂ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Comparison.gaussian_regularised_comparison p μ ν hν
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
