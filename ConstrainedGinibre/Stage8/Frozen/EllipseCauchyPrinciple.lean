module

public import ConstrainedGinibre.Stage7
public import ConstrainedGinibre.Stage8.Frozen.ClosedAxisEllipse

/-! Stage 8 v1. EllipseCauchyPrinciple. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

structure EllipseCauchyPrinciple : Prop where
  values : ∀ (A B : ℝ), 0 < A → 0 < B → A ≠ B →
    let K := closedAxisEllipse 0 A B
    let σ := normalisedArea.restrict K
    (∀ z ∈ K, HasCauchyValue σ z (star z - (((A - B) / (A + B) : ℝ) : ℂ) * z)) ∧
    ∀ z ∉ K, ∃ w : ℂ, 1 < ‖w‖ ∧
      z = (((A + B) / 2 : ℝ) : ℂ) * w + (((A - B) / 2 : ℝ) : ℂ) / w ∧
      HasCauchyValue σ z ((((2 * A * B) / (A + B) : ℝ) : ℂ) / w)

end ConstrainedGinibre
end
