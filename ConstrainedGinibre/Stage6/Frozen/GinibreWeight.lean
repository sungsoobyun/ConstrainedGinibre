module

public import ConstrainedGinibre.Stage5

/-! Stage 6 v2. ginibreWeight. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def ginibreWeight (N : ℕ) (z : Fin N → ℂ) : ℝ :=
  (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·), ‖z i - z j‖ ^ 2) *
    ∏ i : Fin N, Real.exp (-(N : ℝ) * ‖z i‖ ^ 2)

end ConstrainedGinibre
end
