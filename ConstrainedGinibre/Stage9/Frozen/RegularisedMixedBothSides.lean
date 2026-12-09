module

public import ConstrainedGinibre.Stage9.Proofs.Basic

/-! Stage 9 v1. regularisedMixed_both_sides. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularisedMixed_both_sides (p : MixedWall) (ht : 0 < (p.time : ℝ)) :
    0 < regularisedMeasure p {z : ℂ | z.re < (p.wall : ℝ)} ∧
      0 < regularisedMeasure p {z : ℂ | (p.wall : ℝ) < z.re} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.Basic.regularisedMixed_both_sides p ht
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
