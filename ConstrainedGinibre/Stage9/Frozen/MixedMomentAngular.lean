module

public import ConstrainedGinibre.Stage9.Proofs.AngularMoment

/-! Stage 9 v1. mixedMoment_angular. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.mixedMoment_angular (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (q : QParam) :
    let α := Real.arccos (q:ℝ)
    let R := qRadius q
    fullFirstMoment (qWall q) = 2*R/Real.pi*
      (Real.sin α+(Real.pi-α)*Real.cos α-R^2*(Real.sin α)^3/3) ∧
    Real.sin α+(Real.pi-α)*Real.cos α-(Real.sin α)^3/3 =
      (∫ v in α..Real.pi, Real.sin v*(Real.pi-v+Real.sin v*Real.cos v)) ∧
    (2*R/Real.pi)*(∫ v in α..Real.pi, Real.sin v*(Real.pi-v+Real.sin v*Real.cos v))
        ≤ fullFirstMoment (qWall q) ∧
    0 < (2*R/Real.pi)*(∫ v in α..Real.pi, Real.sin v*(Real.pi-v+Real.sin v*Real.cos v)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.AngularMoment.mixedMoment_angular ap kernel weyl removal q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
