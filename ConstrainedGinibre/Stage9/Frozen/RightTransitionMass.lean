module

public import ConstrainedGinibre.Stage9.Proofs.MassTransition

/-! Stage 9 v1. rightTransition_mass. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem rightTransition_mass :
    (∀ q : QParam, normalisedArea (hardBulk q) < ⊤) ∧
    ((fun q : QParam => Real.sqrt 2 - qWall q) ~[atTop] (fun q : QParam => Real.sqrt 2*(1-(q:ℝ)))) ∧
    ((fun q : QParam => (normalisedArea (hardBulk q)).toReal) ~[atTop]
      (fun q : QParam => 4*Real.sqrt 2/(3*Real.pi)*(1-(q:ℝ))^(3/2:ℝ))) ∧
    ((fun q : QParam => (normalisedArea (hardBulk q)).toReal) ~[atTop]
      (fun q : QParam => (2:ℝ)^(7/4:ℝ)/(3*Real.pi)*(Real.sqrt 2-qWall q)^(3/2:ℝ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.MassTransition.rightTransition_mass
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
