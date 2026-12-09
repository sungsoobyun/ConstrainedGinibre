module

public import ConstrainedGinibre.Stage3.Frozen.CountableLipschitzCover

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

structure ContinuousRemovalPrinciple : Prop where
  extend : ∀ (K : Set ℂ) (f : ℂ → ℂ), IsCompact K → CountableLipschitzCover K →
    Continuous f → DifferentiableOn ℂ f Kᶜ → Differentiable ℂ f

end ConstrainedGinibre
end
