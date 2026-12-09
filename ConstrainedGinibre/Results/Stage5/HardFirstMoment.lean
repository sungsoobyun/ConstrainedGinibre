module

public import ConstrainedGinibre.Stage5.Frozen.HardFirstMoment
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem hard_first_moment
      (q : QParam) :
    (∫ z : ℂ, z ∂explicitHardMeasure q) =
      (((2 / 3 : ℝ) * ((3 - qRadius q ^ 2) * qWall q - 2 * qRadius q * (q : ℝ)) : ℝ) : ℂ) := by
  exact @ConstrainedGinibre.Conditional.hard_first_moment Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval q

end ConstrainedGinibre
end
