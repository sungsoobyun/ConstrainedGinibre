module

public import ConstrainedGinibre.Stage5.Proofs.Truncation

/-! Stage 5 v1. logarithmic_truncation_error. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem logarithmic_truncation_error (μ : Measure ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ z : ℂ, ∀ r : ℝ, 0 < r → μ (Metric.ball z r) ≤ ENNReal.ofReal (C * r))
    (z : ℂ) (r : ℝ) (hr : 0 < r) :
    (∫⁻ w, (planeLogKernel z w + ((Real.log r : ℝ) : EReal)).toENNReal ∂μ) ≤
      ENNReal.ofReal (C * r) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage5.Proofs.Truncation.logarithmic_truncation_error μ C hC hb z r hr
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
