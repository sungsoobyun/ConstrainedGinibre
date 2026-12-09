module

public import ConstrainedGinibre.Stage5.Proofs.EquilibriumEnergy

/-! Stage 5 v1. equilibriumEnergy_mixed. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.equilibriumEnergy_mixed (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (uniq : ClosedGaussianUniquenessPrinciple) (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2)) :
    ∃ q : QParam, qWall q = a ∧ IsHardWallEquilibrium a (explicitHardMeasure q) ∧
      ∀ μ : Measure ℂ, IsHardWallEquilibrium a μ →
        (hardWallEnergy a μ : EReal) = (((3 / 4 : ℝ) + mixedRate q : ℝ) : EReal) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage5.Proofs.EquilibriumEnergy.equilibriumEnergy_mixed ap kernel weyl removal newton frostman uniq a ha
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
