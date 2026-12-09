module

public import ConstrainedGinibre.Stage5.Proofs.RobinLimit

/-! Stage 5 v1. hardEulerLagrange_robin_limit. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.hardEulerLagrange_robin_limit (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (q : QParam) :
    ∃ ℓ : ℝ, IsHardRobin q ℓ ∧ Tendsto regularisedRobin (fixedWallFilter q) (𝓝 ℓ) ∧
      ∀ c : ℝ, IsHardRobin q c → c = ℓ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage5.Proofs.RobinLimit.hardEulerLagrange_robin_limit ap kernel weyl removal newton q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
