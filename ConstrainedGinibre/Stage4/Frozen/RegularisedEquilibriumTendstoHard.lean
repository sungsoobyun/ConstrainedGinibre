module

public import ConstrainedGinibre.Stage4.Proofs.WeakEquilibrium

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.regularisedEquilibrium_tendsto_hard (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2)) :
    ∃ (q : QParam) (ν : ProbabilityMeasure ℂ), qWall q = a ∧
      (ν : Measure ℂ) = sliceLimit q ∧ (ν : Measure ℂ) = explicitHardMeasure q ∧
      (∃ m : Ici (0 : ℝ) → ProbabilityMeasure ℂ,
        ∀ᶠ t in atTop, IsQuadraticEquilibrium (wallPenalty t a) (m t : Measure ℂ)) ∧
      ∀ m : Ici (0 : ℝ) → ProbabilityMeasure ℂ,
        (∀ᶠ t in atTop, IsQuadraticEquilibrium (wallPenalty t a) (m t : Measure ℂ)) →
        Tendsto m atTop (𝓝 ν) ∧ ∀ φ : BoundedContinuousFunction ℂ ℝ,
          Tendsto (fun t => ∫ z, φ z ∂(m t : Measure ℂ)) atTop
            (𝓝 ((∫ z in hardBulk q, φ z ∂normalisedArea) +
              ∫ y in Icc (-peakHeight q) (peakHeight q),
                φ (Complex.mk a y) * wallDensity q y)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.WeakEquilibrium.regularisedEquilibrium_tendsto_hard ap kernel weyl removal newton frostman a ha
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
