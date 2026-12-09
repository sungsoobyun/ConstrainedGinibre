module

public import ConstrainedGinibre.Stage9.Proofs.Moment

/-! Stage 9 v1. fullFirstMoment_branches. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.fullFirstMoment_branches (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) :
    (∀ a : ℝ, IsProbabilityMeasure (explicitWallFamily a) ∧
      Integrable (fun z : ℂ => z.re) (explicitWallFamily a)) ∧
    (∀ a ≤ (-1:ℝ), fullFirstMoment a = 0) ∧
      (∀ q : QParam, fullFirstMoment (qWall q) =
        (2/3:ℝ)*((3-qRadius q^2)*qWall q-2*qRadius q*(q:ℝ))) ∧
      ∀ a ≥ Real.sqrt 2, fullFirstMoment a = a :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.Moment.fullFirstMoment_branches ap kernel weyl removal
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
