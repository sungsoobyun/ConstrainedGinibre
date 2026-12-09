module

public import ConstrainedGinibre.Stage4.Frozen.HardWallEnergy

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def IsHardWallEquilibrium (a : ℝ) (μ : Measure ℂ) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ ν : ProbabilityMeasure ℂ,
    hardWallEnergy a μ ≤ hardWallEnergy a (ν : Measure ℂ)

end ConstrainedGinibre
end
