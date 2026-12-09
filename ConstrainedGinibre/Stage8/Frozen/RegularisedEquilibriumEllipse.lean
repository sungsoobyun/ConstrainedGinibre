module

public import ConstrainedGinibre.Stage8.Proofs.Minimum

/-! Stage 8 v1. regularisedEquilibrium_ellipse. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.regularisedEquilibrium_ellipse (ellipse : EllipseCauchyPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (t : Ici (0 : ℝ)) (a : ℝ) (ha : Real.sqrt (1 + (regStrength t : ℝ)) ≤ a) :
    IsProbabilityMeasure (regEllipseMeasure t a) ∧
      (regEllipseMeasure t a).support =
        closedAxisEllipse (regEllipseCentre t a) (regEllipseXRadius t) (regEllipseYRadius t) ∧
      ∀ μ : Measure ℂ, IsQuadraticEquilibrium (wallPenalty t a) μ ↔ μ = regEllipseMeasure t a :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage8.Proofs.Minimum.regularisedEquilibrium_ellipse ellipse newton frostman t a ha
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
