module

public import ConstrainedGinibre.Stage4.Proofs.Levels

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem wallDensity_regular (q : QParam) :
    Measurable (wallDensity q) ∧ (∀ y, 0 ≤ wallDensity q y) ∧
    (∀ y, 0 < wallDensity q y ↔ |y| < peakHeight q) ∧ Integrable (wallDensity q) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Levels.wallDensity_regular q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
