module

public import ConstrainedGinibre.Stage2.Proofs.Coefficients

/-! Stage 2 v1. cosineCoeff_values. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem cosineCoeff_values (α : OpenAngle) :
    cosineCoeff α 0 = 2 * (Real.sin α - α * Real.cos α) / Real.pi ∧
    cosineCoeff α 1 = ((α : ℝ) + Real.sin (2 * α) / 2 -
      2 * Real.cos α * Real.sin α) / Real.pi ∧
    cosineCoeff α 2 = 2 * Real.sin α ^ 3 / (3 * Real.pi) ∧
    ∀ n : ℕ, 2 ≤ n → cosineCoeff α n =
      (Real.sin (((n : ℝ) - 1) * α) / ((n : ℝ) - 1) +
       Real.sin (((n : ℝ) + 1) * α) / ((n : ℝ) + 1) -
       2 * Real.cos α * Real.sin ((n : ℝ) * α) / (n : ℝ)) / Real.pi :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Coefficients.cosineCoeff_values α
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
