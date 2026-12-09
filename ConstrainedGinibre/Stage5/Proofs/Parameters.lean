module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic

/-! Stage 5. Parameters. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.Parameters

theorem hard_parameter_identities (q : QParam) :
    qWall q * qRadius q - (q : ℝ) = qRadius q ^ 2 * Real.sin (qAngle q) ^ 3 / Real.pi ∧
    (qRadius q ^ 2)⁻¹ = 2 - ((qAngle q : ℝ) - (q : ℝ) * Real.sin (qAngle q)) / Real.pi := by
  exact qParam_identities q

end ConstrainedGinibre.Stage5.Proofs.Parameters
end
