module

public import ConstrainedGinibre.Stage6.Proofs.Normalize

/-! Stage 6 v2. ginibreNormalization. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem ginibreNormalization (N : ℕ) (hN : 0 < N) (a : ℝ) :
    0 < ginibrePartition N univ ∧ ginibrePartition N univ < ⊤ ∧
    0 < ginibrePartition N (hardHalfPlane a) ∧ ginibrePartition N (hardHalfPlane a) < ⊤ ∧
    IsProbabilityMeasure (ginibreEigenvalueLaw N) ∧ IsProbabilityMeasure (ginibreMatrixLaw N) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage6.Proofs.Normalize.ginibreNormalization N hN a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
