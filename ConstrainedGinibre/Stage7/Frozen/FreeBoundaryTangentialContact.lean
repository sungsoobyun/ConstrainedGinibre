module

public import ConstrainedGinibre.Stage7.Proofs.Tangents

/-! Stage 7 v1. freeBoundary_tangential_contact. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem freeBoundary_tangential_contact (q : QParam) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let γ := freeBoundaryArc q s
    let v := (-s) • Complex.I
    γ 0 = Complex.mk (qWall q) (s * contactHeight q) ∧
      (∀ᶠ h : ℝ in 𝓝[>] 0, γ h ∈ frontier (hardBulk q) ∧
        γ 0 + h • v ∈ frontier (hardBulk q) ∧ DifferentiableAt ℝ γ h ∧ deriv γ h ≠ 0) ∧
      Tendsto (fun h : ℝ => ‖deriv γ h‖⁻¹ • deriv γ h) (𝓝[>] 0) (𝓝 v) ∧
      Tendsto (fun h : ℝ => InnerProductGeometry.angle (deriv γ h) v) (𝓝[>] 0) (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage7.Proofs.Tangents.freeBoundary_tangential_contact q s hs
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
