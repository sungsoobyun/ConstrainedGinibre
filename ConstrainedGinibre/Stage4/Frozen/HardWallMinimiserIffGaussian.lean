module

public import ConstrainedGinibre.Stage4.Proofs.Comparison

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem hardWall_minimiser_iff_gaussian (a : ℝ) (μ : ProbabilityMeasure ℂ)
    (hf : ∃ η : ProbabilityMeasure ℂ, hardWallEnergy a (η : Measure ℂ) < ⊤) :
    IsHardWallEquilibrium a (μ : Measure ℂ) ↔ MinimisesGaussianOn (hardHalfPlane a) μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Comparison.hardWall_minimiser_iff_gaussian a μ hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
