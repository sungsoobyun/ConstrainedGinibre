module

public import ConstrainedGinibre.Stage5
public import Mathlib.MeasureTheory.Constructions.Pi

/-! Stage 6 v2. ginibreMatrixLaw. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def ginibreMatrixLaw (N : ℕ) : Measure (Fin N → Fin N → ℂ) :=
  Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin N =>
    normalisedArea.withDensity (fun z => ENNReal.ofReal ((N : ℝ) * Real.exp (-(N : ℝ) * ‖z‖ ^ 2)))))

end ConstrainedGinibre
end
