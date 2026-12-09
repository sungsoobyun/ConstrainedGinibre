module

public import ConstrainedGinibre.Stage5.Proofs.Parameters

/-! Stage 5 v1. hard_parameter_identities. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem hard_parameter_identities (q : QParam) :
    qWall q * qRadius q - (q : ℝ) = qRadius q ^ 2 * Real.sin (qAngle q) ^ 3 / Real.pi ∧
    (qRadius q ^ 2)⁻¹ = 2 - ((qAngle q : ℝ) - (q : ℝ) * Real.sin (qAngle q)) / Real.pi :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage5.Proofs.Parameters.hard_parameter_identities q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
