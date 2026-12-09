module

public import ConstrainedGinibre.Stage3.Proofs.Transforms

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.regularisedLogPotential_spec (newton : NewtonianDensityPrinciple) (p : MixedWall) :
    ContDiff ℝ 1 (regularisedLogPotential p) ∧ ∀ z : ℂ,
      logPositiveMass (regularisedMeasure p) z < ⊤ ∧ logNegativeMass (regularisedMeasure p) z < ⊤ ∧
      HasLogPotentialValue (regularisedMeasure p) z (regularisedLogPotential p z : EReal) ∧
      HasCauchyValue (regularisedMeasure p) z (regularisedCauchy p z) ∧
      ∀ h : ℂ, fderiv ℝ (regularisedLogPotential p) z h = -(regularisedCauchy p z * h).re :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Transforms.regularisedLogPotential_spec newton p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
