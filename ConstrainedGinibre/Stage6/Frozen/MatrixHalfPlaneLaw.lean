module

public import ConstrainedGinibre.Stage6.Proofs.Law

/-! Stage 6 v2. matrixHalfPlane_law. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.matrixHalfPlane_law (law : GinibreEigenvalueLawPrinciple) (N : ℕ) (hN : 0 < N) (a : ℝ) :
    MeasurableSet (matrixHalfPlane N a) ∧
    ginibreMatrixLaw N (matrixHalfPlane N a) = ginibreEigenvalueLaw N (allIn N (hardHalfPlane a)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage6.Proofs.Law.matrixHalfPlane_law law N hN a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
