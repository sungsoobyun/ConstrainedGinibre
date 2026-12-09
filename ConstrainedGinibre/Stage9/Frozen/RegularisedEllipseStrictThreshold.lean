module

public import ConstrainedGinibre.Stage9.Proofs.Threshold

/-! Stage 9 v1. regularisedEllipse_strict_threshold. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularisedEllipse_strict_threshold (t : Ici (0 : ℝ)) (a : ℝ) :
    let E := closedAxisEllipse (regEllipseCentre t a) (regEllipseXRadius t) (regEllipseYRadius t)
    (E ⊆ {z : ℂ | z.re < a} ↔ regEllipseYRadius t < a) ∧
      ((∃ z ∈ E, a < z.re) ↔ a < regEllipseYRadius t) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.Threshold.regularisedEllipse_strict_threshold t a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
