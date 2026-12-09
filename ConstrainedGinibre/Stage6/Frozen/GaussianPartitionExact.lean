module

public import ConstrainedGinibre.Stage6.Proofs.Law

/-! Stage 6 v2. gaussianPartition_exact. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem Conditional.gaussianPartition_exact (law : GinibreEigenvalueLawPrinciple) (N : ℕ) (hN : 0 < N) :
    (ginibrePartition N univ).toReal =
      (N.factorial : ℝ) * (∏ j ∈ Finset.range N, (j.factorial : ℝ)) / (N : ℝ) ^ (N * (N+1) / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage6.Proofs.Law.gaussianPartition_exact law N hN
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
