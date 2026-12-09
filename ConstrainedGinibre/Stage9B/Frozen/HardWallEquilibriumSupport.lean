module

public import ConstrainedGinibre.Stage9B.Proofs.Measures

/-! Stage 9B v1. hard_wall_equilibrium_support. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.hard_wall_equilibrium_support (ap : AnnularArgumentPrinciple)
    (kernel : CauchyDensityPrinciple) (weyl : DbarWeylPrinciple)
    (removal : ContinuousRemovalPrinciple) (newton : NewtonianDensityPrinciple)
    (frostman : QuadraticFrostmanPrinciple) (uniq : ClosedGaussianUniquenessPrinciple)
    (q : QParam) (μ : Measure ℂ) (hμ : IsHardWallEquilibrium (qWall q) μ) :
    μ.support = closure (hardBulk q) ∪
      {z : ℂ | z.re = qWall q ∧ |z.im| ≤ peakHeight q} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9B.Proofs.Measures.hard_wall_equilibrium_support ap kernel weyl removal newton frostman uniq q μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
