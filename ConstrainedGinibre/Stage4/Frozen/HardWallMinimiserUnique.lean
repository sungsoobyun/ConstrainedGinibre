module

public import ConstrainedGinibre.Stage4.Proofs.Comparison

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.hardWall_minimiser_unique (uniq : ClosedGaussianUniquenessPrinciple) (a : ℝ)
    (hf : ∃ η : ProbabilityMeasure ℂ, hardWallEnergy a (η : Measure ℂ) < ⊤)
    (μ ν : ProbabilityMeasure ℂ) (hμ : IsHardWallEquilibrium a (μ : Measure ℂ))
    (hν : IsHardWallEquilibrium a (ν : Measure ℂ)) :
    μ = ν :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Comparison.hardWall_minimiser_unique uniq a hf μ ν hμ hν
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
