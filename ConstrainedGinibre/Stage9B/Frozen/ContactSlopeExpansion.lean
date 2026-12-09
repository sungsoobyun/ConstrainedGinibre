module

public import ConstrainedGinibre.Stage9B.Proofs.Slopes

/-! Stage 9B v1. contact_slope_expansion. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem contact_slope_expansion (q : QParam) :
    (fun h : ℝ => deriv (hardHeight q) ((q : ℝ) + h / qRadius q) / qRadius q +
      Real.log (1 / h) / Real.pi) =O[𝓝[>] 0] (fun _ : ℝ => (1 : ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9B.Proofs.Slopes.contact_slope_expansion q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
