module

public import ConstrainedGinibre.Stage4.Proofs.Families

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.fixedWall_equilibria_iff (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (q : QParam) (m : Ici (0 : ℝ) → ProbabilityMeasure ℂ) :
    (∀ᶠ t in atTop, IsQuadraticEquilibrium (wallPenalty t (qWall q)) (m t : Measure ℂ)) ↔
      TracksRegularised (qWall q) m :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Families.fixedWall_equilibria_iff ap kernel weyl removal newton frostman q m
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
