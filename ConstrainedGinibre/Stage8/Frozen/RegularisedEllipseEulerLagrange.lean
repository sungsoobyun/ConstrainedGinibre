module

public import ConstrainedGinibre.Stage8.Proofs.Potential

/-! Stage 8 v1. regularisedEllipse_eulerLagrange. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.regularisedEllipse_eulerLagrange (ellipse : EllipseCauchyPrinciple)
    (newton : NewtonianDensityPrinciple) (t : Ici (0 : ℝ)) (ht : 0 < (t : ℝ))
    (a : ℝ) (ha : Real.sqrt (1 + (regStrength t : ℝ)) ≤ a) :
    ∃ (u : ℂ → ℝ) (k : ℝ), Continuous u ∧
      (∀ z, HasLogPotentialValue (regEllipseMeasure t a) z (u z : EReal)) ∧
      (∀ z ∈ closedAxisEllipse (regEllipseCentre t a) (regEllipseXRadius t) (regEllipseYRadius t),
        2 * u z + quadraticField (wallPenalty t a) z = k) ∧
      ∀ z, k ≤ 2 * u z + quadraticField (wallPenalty t a) z :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage8.Proofs.Potential.regularisedEllipse_eulerLagrange ellipse newton t ht a ha
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
