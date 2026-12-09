module

public import ConstrainedGinibre.Stage5.Proofs.Potential

/-! Stage 5 v1. hardLogPotential_spec. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem hardLogPotential_spec (q : QParam) :
    Continuous (hardLogPotential q) ∧ ∀ z : ℂ,
      logPositiveMass (explicitHardMeasure q) z < ⊤ ∧ logNegativeMass (explicitHardMeasure q) z < ⊤ ∧
      HasLogPotentialValue (explicitHardMeasure q) z ((hardLogPotential q z : ℝ) : EReal) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage5.Proofs.Potential.hardLogPotential_spec q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
