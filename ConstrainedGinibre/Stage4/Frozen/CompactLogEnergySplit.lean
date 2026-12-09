module

public import ConstrainedGinibre.Stage4.Proofs.SignedEnergy

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem compactLogEnergy_split (ν : ProbabilityMeasure ℂ) (hK : IsCompact (ν : Measure ℂ).support) :
    (∫⁻ zw : ℂ × ℂ, (-(planeLogKernel zw.1 zw.2)).toENNReal
      ∂((ν : Measure ℂ).prod (ν : Measure ℂ))) < ⊤ ∧
    (quadraticWeightedEnergy 0 (ν : Measure ℂ) : EReal) = compactLogEnergy (ν : Measure ℂ) +
      ((∫ z, ‖z‖ ^ 2 ∂(ν : Measure ℂ)) : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.SignedEnergy.compactLogEnergy_split ν hK
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
