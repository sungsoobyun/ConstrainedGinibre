module

public import ConstrainedGinibre.Stage3.Frozen.QuadraticField
public import ConstrainedGinibre.Stage3.Frozen.HasLogPotentialValue
public import ConstrainedGinibre.Stage3.Frozen.QuadraticWeightedEnergy

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

structure QuadraticFrostmanPrinciple : Prop where
  sufficesForMinimum : ∀ (V : ℂ → ℝ≥0) (μ : Measure ℂ) (u : ℂ → ℝ) (ℓ : ℝ),
    Continuous V → Tendsto (fun z => quadraticField V z - 2 * Real.log ‖z‖) (cocompact ℂ) atTop →
    IsProbabilityMeasure μ → IsCompact μ.support →
    quadraticWeightedEnergy V μ < ⊤ → Continuous u →
    (∀ z, HasLogPotentialValue μ z (u z : EReal)) →
    (∀ z ∈ μ.support, 2 * u z + quadraticField V z = ℓ) →
    (∀ z, ℓ ≤ 2 * u z + quadraticField V z) →
    ∀ ν : ProbabilityMeasure ℂ, (ν : Measure ℂ) ≠ μ →
      quadraticWeightedEnergy V μ < quadraticWeightedEnergy V (ν : Measure ℂ)

end ConstrainedGinibre
end
