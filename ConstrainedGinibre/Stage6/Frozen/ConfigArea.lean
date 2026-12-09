module

public import ConstrainedGinibre.Stage5
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Stage 6 v2. configArea. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def configArea (N : ℕ) : Measure (Fin N → ℂ) :=
  Measure.pi (fun _ : Fin N => normalisedArea)

end ConstrainedGinibre
end
