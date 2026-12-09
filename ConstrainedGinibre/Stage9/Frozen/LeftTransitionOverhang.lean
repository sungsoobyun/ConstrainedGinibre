module

public import ConstrainedGinibre.Stage9.Proofs.Overhang

/-! Stage 9 v1. leftTransition_overhang. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem leftTransition_overhang :
    ((fun q : QParam => peakHeight q - contactHeight q) ~[atBot]
      (fun q : QParam => (4*Real.exp (-2)/Real.pi)*(1+(q:ℝ))*
        Real.exp (-Real.pi / Real.sqrt (2*(1+(q:ℝ)))))) ∧
    ((fun q : QParam => peakHeight q - contactHeight q) =o[atBot] (fun q : QParam => contactHeight q)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.Overhang.leftTransition_overhang
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
