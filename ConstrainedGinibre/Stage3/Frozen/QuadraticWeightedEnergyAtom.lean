module

public import ConstrainedGinibre.Stage3.Proofs.Energy

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem quadraticWeightedEnergy_atom (V : ℂ → ℝ≥0) (hV : Measurable V)
    (ν : ProbabilityMeasure ℂ) (z : ℂ) (hz : 0 < (ν : Measure ℂ) {z}) :
    quadraticWeightedEnergy V (ν : Measure ℂ) = ⊤ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Energy.quadraticWeightedEnergy_atom V hV ν z hz
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
