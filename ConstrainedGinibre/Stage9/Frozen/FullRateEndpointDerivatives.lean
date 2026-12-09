module

public import ConstrainedGinibre.Stage9.Proofs.EndpointRates

/-! Stage 9 v1. fullRate_endpoint_derivatives. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem fullRate_endpoint_derivatives (k : ℕ) (hk : k ∈ Icc 1 3) :
    let p := (7/2 : ℝ)
    let d := ∏ j ∈ Finset.range k, (p - (j:ℝ))
    ((fun h : ℝ => iteratedDeriv k leftRateGap h -
        (2:ℝ)^(13/2:ℝ)/(105*Real.pi)*d*h^(p-(k:ℝ)))
      =O[𝓝[>] 0] (fun h : ℝ => h^(4-k))) ∧
    ((fun h : ℝ => iteratedDeriv k rightRateGap h -
        (2:ℝ)^(15/4:ℝ)/(105*Real.pi)*d*h^(p-(k:ℝ)))
      =O[𝓝[>] 0] (fun h : ℝ => h^(4-k))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.EndpointRates.fullRate_endpoint_derivatives k hk
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
