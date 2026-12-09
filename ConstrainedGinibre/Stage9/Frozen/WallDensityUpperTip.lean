module

public import ConstrainedGinibre.Stage9.Proofs.Tip

/-! Stage 9 v1. wallDensity_upper_tip. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem wallDensity_upper_tip (q : QParam) :
    let b := peakHeight q
    let d := deriv (deriv (hardHeight q)) (peakPoint q : ℝ)
    d < 0 ∧ (wallDensity q ~[𝓝[<] b]
      (fun y : ℝ => 2*qRadius q/Real.pi * Real.sqrt (2*(b-y)/(-d)))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.Tip.wallDensity_upper_tip q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
