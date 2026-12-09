module

public import ConstrainedGinibre.Stage5.Frozen.HardQuadraticMoment
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.NewtonC
public import ConstrainedGinibre.ProofInputs.Providers
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem hard_quadratic_moment
      (q : QParam) :
    (∫ z : ℂ, ‖z‖ ^ 2 ∂explicitHardMeasure q) =
      1 / 2 + qWall q * ∫ z : ℂ, z.re ∂explicitHardMeasure q := by
  exact @ConstrainedGinibre.Conditional.hard_quadratic_moment Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity Stage10B.frostman q

end ConstrainedGinibre
end
