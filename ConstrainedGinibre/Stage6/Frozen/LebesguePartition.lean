module

public import ConstrainedGinibre.Stage5
public import Mathlib.MeasureTheory.Constructions.Pi
public import ConstrainedGinibre.Stage6.Frozen.GinibreWeight
public import ConstrainedGinibre.Stage6.Frozen.AllIn

/-! Stage 6 v2. lebesguePartition. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def lebesguePartition (N : ℕ) (K : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ z in allIn N K, ENNReal.ofReal (ginibreWeight N z)
    ∂Measure.pi (fun _ : Fin N => (volume : Measure ℂ))

end ConstrainedGinibre
end
