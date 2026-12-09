module

public import ConstrainedGinibre.Stage2.Proofs.Logarithm

/-! Stage 2 v1. logRatio_branch. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "Lform" => fun (α : OpenAngle) (w : ℂ) =>
  Complex.log (1 - unitAt (-(α : ℝ)) / w) - Complex.log (1 - unitAt (α : ℝ) / w)

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem logRatio_branch (α : OpenAngle) :
    AnalyticOnNhd ℂ (Lform α) openExterior ∧ Tendsto (Lform α) (cocompact ℂ) (𝓝 0) ∧
    ∀ w : openExterior, Complex.exp (exteriorLogRatio α w) =
      ((w : ℂ) - unitAt (-(α : ℝ))) / ((w : ℂ) - unitAt (α : ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Logarithm.logRatio_branch α
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
