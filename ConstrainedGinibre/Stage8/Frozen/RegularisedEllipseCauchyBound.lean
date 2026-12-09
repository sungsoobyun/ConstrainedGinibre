module

public import ConstrainedGinibre.Stage8.Proofs.Cauchy

/-! Stage 8 v1. regularisedEllipse_cauchy_bound. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.regularisedEllipse_cauchy_bound (ellipse : EllipseCauchyPrinciple)
    (t : Ici (0 : ℝ)) (ht : 0 < (t : ℝ)) (a : ℝ) (z : ℂ)
    (hz : z ∉ closedAxisEllipse (regEllipseCentre t a) (regEllipseXRadius t) (regEllipseYRadius t)) :
    ∃ v : ℂ, HasCauchyValue (regEllipseMeasure t a) z v ∧ ‖v‖ ≤ Real.sqrt (1 + (regStrength t : ℝ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage8.Proofs.Cauchy.regularisedEllipse_cauchy_bound ellipse t ht a z hz
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
