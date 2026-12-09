module

public import ConstrainedGinibre.Stage8.Frozen.RegularisedEquilibriumDisc
public import ConstrainedGinibre.ProofInputs.Providers

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem regularisedEquilibrium_disc
    (t : Ici (0 : ℝ)) (a : ℝ) (ha : a ≤ -1) :
    IsProbabilityMeasure circularLaw ∧ circularLaw.support = Metric.closedBall 0 1 ∧
      ∀ μ : Measure ℂ, IsQuadraticEquilibrium (wallPenalty t a) μ ↔ μ = circularLaw := by
  exact @ConstrainedGinibre.Conditional.regularisedEquilibrium_disc Stage10B.frostman t a ha

end ConstrainedGinibre
end
