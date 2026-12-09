module

public import ConstrainedGinibre.Stage5.Frozen.RegularisedFirstMoment
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem regularised_first_moment
      (p : MixedWall) :
    (∫ z : ℂ, z ∂regularisedMeasure p) =
      ((p.constantTerm - 2 * p.strength * p.radius ^ 3 * Real.sin p.angle ^ 3 /
        (3 * Real.pi) : ℝ) : ℂ) := by
  exact @ConstrainedGinibre.Conditional.regularised_first_moment Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval p

end ConstrainedGinibre
end
