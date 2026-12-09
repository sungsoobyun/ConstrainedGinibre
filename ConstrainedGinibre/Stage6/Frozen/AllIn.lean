module

public import ConstrainedGinibre.Stage5

/-! Stage 6 v2. allIn. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def allIn (N : ℕ) (K : Set ℂ) : Set (Fin N → ℂ) := {z | ∀ i, z i ∈ K}

end ConstrainedGinibre
end
