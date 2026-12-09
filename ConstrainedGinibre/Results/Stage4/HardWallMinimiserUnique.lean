module

public import ConstrainedGinibre.Stage4.Frozen.HardWallMinimiserUnique
public import ConstrainedGinibre.ProofInputs.Providers

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem hardWall_minimiser_unique  (a : ℝ)
    (hf : ∃ η : ProbabilityMeasure ℂ, hardWallEnergy a (η : Measure ℂ) < ⊤)
    (μ ν : ProbabilityMeasure ℂ) (hμ : IsHardWallEquilibrium a (μ : Measure ℂ))
    (hν : IsHardWallEquilibrium a (ν : Measure ℂ)) :
    μ = ν := by
  exact @ConstrainedGinibre.Conditional.hardWall_minimiser_unique Stage10B.gaussianUnique a hf μ ν hμ hν

end ConstrainedGinibre
end
