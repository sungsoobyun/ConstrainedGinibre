module

public import ConstrainedGinibre.Stage4.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def TracksRegularised (a : ℝ) (m : Ici (0 : ℝ) → ProbabilityMeasure ℂ) : Prop :=
  ∀ᶠ t in atTop, ∃ h : a ∈ mixedWalls (regStrength t),
    ((m t : ProbabilityMeasure ℂ) : Measure ℂ) = regularisedMeasure ⟨t, ⟨a, h⟩⟩

end ConstrainedGinibre
end
