module

public import ConstrainedGinibre.Stage9.Frozen.LeftTransitionCircular
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem leftTransition_circular
    (φ : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun q : QParam => ∫ z, φ z ∂explicitHardMeasure q) atBot
      (𝓝 (∫ z, φ z ∂circularLaw)) := by
  exact @ConstrainedGinibre.Conditional.leftTransition_circular Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval φ

end ConstrainedGinibre
end
