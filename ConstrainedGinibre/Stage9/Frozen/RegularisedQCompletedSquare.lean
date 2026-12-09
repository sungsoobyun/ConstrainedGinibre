module

public import ConstrainedGinibre.Stage9.Proofs.Basic

/-! Stage 9 v1. regularisedQ_completed_square. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularisedQ_completed_square (t : Ici (0 : ℝ)) (a : ℝ) (z : ℂ) :
    regularisedQ t a z = if z.re < a then
      (1+(t:ℝ))*(z.re-a*(t:ℝ)/(1+(t:ℝ)))^2 + z.im^2 + a^2*(t:ℝ)/(1+(t:ℝ))
      else z.re^2+z.im^2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.Basic.regularisedQ_completed_square t a z
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
