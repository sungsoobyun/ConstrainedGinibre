module

public import ConstrainedGinibre.Stage4.Proofs.Truncation

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem boundedLogKernel_approximation (K : Set ℂ) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ n : ℕ, Continuous (boundedLogKernel B n) ∧
        ∀ zw, -B ≤ boundedLogKernel B n zw ∧ boundedLogKernel B n zw ≤ (n : ℝ)) ∧
      (∀ zw, Monotone (fun n => boundedLogKernel B n zw)) ∧
      ∀ z ∈ K, ∀ w ∈ K,
        (⨆ n : ℕ, ((boundedLogKernel B n (z,w) : ℝ) : EReal)) = planeLogKernel z w :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Truncation.boundedLogKernel_approximation K hK
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
