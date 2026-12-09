module

public import ConstrainedGinibre.Stage3.Frozen.RegularisedLogPotentialSpec
public import ConstrainedGinibre.ProofInputs.NewtonC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem regularisedLogPotential_spec  (p : MixedWall) :
    ContDiff ℝ 1 (regularisedLogPotential p) ∧ ∀ z : ℂ,
      logPositiveMass (regularisedMeasure p) z < ⊤ ∧ logNegativeMass (regularisedMeasure p) z < ⊤ ∧
      HasLogPotentialValue (regularisedMeasure p) z (regularisedLogPotential p z : EReal) ∧
      HasCauchyValue (regularisedMeasure p) z (regularisedCauchy p z) ∧
      ∀ h : ℂ, fderiv ℝ (regularisedLogPotential p) z h = -(regularisedCauchy p z * h).re := by
  exact @ConstrainedGinibre.Conditional.regularisedLogPotential_spec Stage10C.newtonianDensity p

end ConstrainedGinibre
end
