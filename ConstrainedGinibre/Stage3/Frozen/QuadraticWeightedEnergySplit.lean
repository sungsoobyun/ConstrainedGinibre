module

public import ConstrainedGinibre.Stage3.Proofs.Energy

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem quadraticWeightedEnergy_split (V : ℂ → ℝ≥0) (hV : Measurable V) (ν : ProbabilityMeasure ℂ)
    (hdiag : ∀ᵐ zw ∂((ν : Measure ℂ).prod (ν : Measure ℂ)), zw.1 ≠ zw.2)
    (hk : Integrable (fun zw : ℂ × ℂ => (planeLogKernel zw.1 zw.2).toReal)
      ((ν : Measure ℂ).prod (ν : Measure ℂ))) (hq : Integrable (quadraticField V) (ν : Measure ℂ)) :
    (quadraticWeightedEnergy V (ν : Measure ℂ) : EReal) =
      (((∫ zw : ℂ × ℂ, (planeLogKernel zw.1 zw.2).toReal ∂((ν : Measure ℂ).prod (ν : Measure ℂ))) +
        (∫ z, quadraticField V z ∂(ν : Measure ℂ)) : ℝ) : EReal) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Energy.quadraticWeightedEnergy_split V hV ν hdiag hk hq
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
