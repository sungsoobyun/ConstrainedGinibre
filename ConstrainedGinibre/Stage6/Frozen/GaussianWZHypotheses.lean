module

public import ConstrainedGinibre.Stage5

/-! Stage 6 v2. GaussianWZHypotheses. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def GaussianWZHypotheses (K : Set ℂ) (μ : Measure ℂ) : Prop :=
  IsClosed K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    (∀ᶠ z in cocompact ℂ ⊓ Filter.principal K, 2 * Real.log (1 + ‖z‖) ≤ ‖z‖ ^ 2 / 2) ∧
    IsProbabilityMeasure μ ∧ μ.support ⊆ K ∧
    Integrable (fun z : ℂ => ‖z‖ ^ 2) μ ∧
    (∫⁻ zw : ℂ × ℂ, (planeLogKernel zw.1 zw.2).toENNReal ∂(μ.prod μ)) < ⊤ ∧
    (∫⁻ zw : ℂ × ℂ, (-(planeLogKernel zw.1 zw.2)).toENNReal ∂(μ.prod μ)) < ⊤

end ConstrainedGinibre
end
