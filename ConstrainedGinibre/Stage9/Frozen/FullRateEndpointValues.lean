module

public import ConstrainedGinibre.Stage9.Proofs.EndpointRates

/-! Stage 9 v1. fullRate_endpoint_values. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem fullRate_endpoint_values :
    (fun h : ℝ => leftRateGap h - (2:ℝ)^(13/2:ℝ)/(105*Real.pi)*h^(7/2:ℝ))
      =O[𝓝[>] 0] (fun h : ℝ => h^4) ∧
    (fun h : ℝ => rightRateGap h - (2:ℝ)^(15/4:ℝ)/(105*Real.pi)*h^(7/2:ℝ))
      =O[𝓝[>] 0] (fun h : ℝ => h^4) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.EndpointRates.fullRate_endpoint_values
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
