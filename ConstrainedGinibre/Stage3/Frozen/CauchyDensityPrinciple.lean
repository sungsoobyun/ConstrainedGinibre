module

public import ConstrainedGinibre.Stage3.Frozen.HasWeakDbarOn
public import ConstrainedGinibre.Stage3.Frozen.DensityMeasure
public import ConstrainedGinibre.Stage3.Frozen.BoundedCompactDensity
public import ConstrainedGinibre.Stage3.Frozen.HasCauchyValue

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

structure CauchyDensityPrinciple : Prop where
  transform : ∀ ρ : ℂ → ℝ≥0, BoundedCompactDensity ρ →
    ∃ C : ℂ → ℂ, (∀ z, HasCauchyValue (densityMeasure ρ) z (C z)) ∧
      Continuous C ∧ HasWeakDbarOn C (fun z => ((ρ z : ℝ) : ℂ)) univ

end ConstrainedGinibre
end
