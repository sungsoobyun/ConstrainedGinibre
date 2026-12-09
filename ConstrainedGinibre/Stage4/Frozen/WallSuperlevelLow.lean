module

public import ConstrainedGinibre.Stage4.Proofs.Levels

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem wallSuperlevel_low (q : QParam) (y : ℝ) (hc : |y| ≤ contactHeight q) :
    wallSuperlevel q y = Ioo (uMinus q ⟨|y|, abs_nonneg y, hc.trans (height_at_peak q).2.2.1.le⟩ : ℝ) (q : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Levels.wallSuperlevel_low q y hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
