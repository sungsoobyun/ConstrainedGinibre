module

public import ConstrainedGinibre.Stage4.Proofs.Minimum

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.constrainedEquilibrium_mixed (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (uniq : ClosedGaussianUniquenessPrinciple) (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2)) :
    ∃ q : QParam, qWall q = a ∧
      IsProbabilityMeasure (explicitHardMeasure q) ∧ (explicitHardMeasure q).support ⊆ hardHalfPlane a ∧
      hardWallEnergy a (explicitHardMeasure q) < ⊤ ∧
      (∃! μ : Measure ℂ, IsHardWallEquilibrium a μ) ∧
      (∀ μ : Measure ℂ, IsHardWallEquilibrium a μ ↔ μ = explicitHardMeasure q) ∧
      explicitHardMeasure q = normalisedArea.restrict (hardBulk q) +
        Measure.map (Complex.mk a)
          ((volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (wallDensity q y))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Minimum.constrainedEquilibrium_mixed ap kernel weyl removal newton frostman uniq a ha
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
