module

public import ConstrainedGinibre.Stage3.Frozen.RegularisedCauchySpec
public import ConstrainedGinibre.ProofInputs.WeakC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem regularisedCauchy_spec  (p : MixedWall) :
    (∀ z, HasCauchyValue (regularisedMeasure p) z (regularisedCauchy p z)) ∧
    Continuous (regularisedCauchy p) ∧
    HasWeakDbarOn (regularisedCauchy p) (fun z => ((regularisedDensity p z : ℝ) : ℂ)) univ := by
  exact @ConstrainedGinibre.Conditional.regularisedCauchy_spec Stage10C.cauchyDensity p

end ConstrainedGinibre
end
