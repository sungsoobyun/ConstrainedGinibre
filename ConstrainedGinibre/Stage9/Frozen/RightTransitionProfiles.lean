module

public import ConstrainedGinibre.Stage9.Proofs.Profiles

/-! Stage 9 v1. rightTransition_profiles. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem rightTransition_profiles :
    Tendsto qRadius atTop (𝓝 (1 / Real.sqrt 2)) ∧
      ∀ u ∈ Icc (-1 : ℝ) 1, Tendsto (fun q : QParam => hardHeight q u) atTop
        (𝓝 (Real.sqrt 2 * Real.sqrt (1-u^2))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.Profiles.rightTransition_profiles
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
