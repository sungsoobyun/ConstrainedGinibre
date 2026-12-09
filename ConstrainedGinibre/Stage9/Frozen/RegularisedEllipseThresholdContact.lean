module

public import ConstrainedGinibre.Stage9.Proofs.Threshold

/-! Stage 9 v1. regularisedEllipse_threshold_contact. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularisedEllipse_threshold_contact (t : Ici (0 : ℝ)) :
    let a := regEllipseYRadius t
    let E := closedAxisEllipse (regEllipseCentre t a) (regEllipseXRadius t) (regEllipseYRadius t)
    let γ (θ : ℝ) := Complex.mk (regEllipseCentre t a + regEllipseXRadius t * Real.cos θ)
      (regEllipseYRadius t * Real.sin θ)
    (∀ θ, γ θ ∈ frontier E) ∧ E ∩ {z : ℂ | z.re = a} = {(a:ℂ)} ∧
      γ 0 = (a:ℂ) ∧ HasDerivAt γ ((regEllipseYRadius t : ℂ)*Complex.I) 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.Threshold.regularisedEllipse_threshold_contact t
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
