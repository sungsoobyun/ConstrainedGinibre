module

public import ConstrainedGinibre.Stage4.Proofs.Levels

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem wallSuperlevel_middle (q : QParam) (y : ℝ) (hc : contactHeight q < |y|)
    (hb : |y| < peakHeight q) :
    wallSuperlevel q y = Ioo (uMinus q ⟨|y|, abs_nonneg y, hb.le⟩ : ℝ)
      (uPlus q ⟨|y|, hc.le, hb.le⟩ : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Levels.wallSuperlevel_middle q y hc hb
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
