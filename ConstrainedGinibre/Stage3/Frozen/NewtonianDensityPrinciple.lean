module

public import ConstrainedGinibre.Stage3.Frozen.DensityMeasure
public import ConstrainedGinibre.Stage3.Frozen.BoundedCompactDensity
public import ConstrainedGinibre.Stage3.Frozen.HasLogPotentialValue
public import ConstrainedGinibre.Stage3.Frozen.HasCauchyValue

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

structure NewtonianDensityPrinciple : Prop where
  potential : ∀ ρ : ℂ → ℝ≥0, BoundedCompactDensity ρ →
    ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧
      (∀ z, HasLogPotentialValue (densityMeasure ρ) z (u z : EReal)) ∧
      ∀ z, ∃ c : ℂ, HasCauchyValue (densityMeasure ρ) z c ∧
        ∀ h : ℂ, fderiv ℝ u z h = -(c * h).re

end ConstrainedGinibre
end
