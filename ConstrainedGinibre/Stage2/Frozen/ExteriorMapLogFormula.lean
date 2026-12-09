module

public import ConstrainedGinibre.Stage2.Proofs.Expansion

/-! Stage 2 v1. exteriorMap_log_formula. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem exteriorMap_log_formula (p : MixedWall) (w : openExterior) :
    exteriorMap p w = (p.radius : ℂ) * w + (p.constantTerm : ℂ) +
      ((p.strength * p.radius : ℝ) : ℂ) *
        (((p.angle / Real.pi - 1 : ℝ) : ℂ) / w - (Real.sin p.angle / Real.pi : ℝ)) +
      ((p.strength * p.radius : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) *
        ((w : ℂ) + (w : ℂ)⁻¹ - 2 * (Real.cos p.angle : ℂ)) * exteriorLogRatio p.angle w :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Expansion.exteriorMap_log_formula p w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
