module

public import ConstrainedGinibre.Stage4.Proofs.Levels

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem wallDensity_sections (q : QParam) (y : ℝ) :
    MeasurableSet (wallSuperlevel q y) ∧
    wallDensity q y = qRadius q / Real.pi * (volume (wallSuperlevel q y)).toReal :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Levels.wallDensity_sections q y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
