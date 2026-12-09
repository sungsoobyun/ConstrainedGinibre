module

public import ConstrainedGinibre.Stage9.Proofs.Inverse

/-! Stage 9 v1. rightTransition_inverse_branches. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem rightTransition_inverse_branches (y : ℝ) (hy : y ∈ Ioo 0 (Real.sqrt 2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q : QParam in atTop,
      ∃ (hl : y ∈ Icc 0 (peakHeight q)) (hu : y ∈ Icc (contactHeight q) (peakHeight q)),
        |(uMinus q ⟨y,hl⟩ : ℝ) + Real.sqrt (1-y^2/2)| < ε ∧
        |(uPlus q ⟨y,hu⟩ : ℝ) - Real.sqrt (1-y^2/2)| < ε :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.Inverse.rightTransition_inverse_branches y hy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
