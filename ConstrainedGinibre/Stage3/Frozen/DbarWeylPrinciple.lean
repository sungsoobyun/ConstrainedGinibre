module

public import ConstrainedGinibre.Stage3.Frozen.HasWeakDbarOn

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

structure DbarWeylPrinciple : Prop where
  holomorphic : ∀ (Ω : Set ℂ) (f : ℂ → ℂ), IsOpen Ω → ContinuousOn f Ω →
    HasWeakDbarOn f (fun _ => 0) Ω → DifferentiableOn ℂ f Ω

end ConstrainedGinibre
end
