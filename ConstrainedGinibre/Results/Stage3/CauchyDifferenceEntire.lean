module

public import ConstrainedGinibre.Stage3.Frozen.CauchyDifferenceEntire
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem cauchyDifference_entire
      (p : MixedWall) :
    Differentiable ℂ (fun z => piecewiseCauchy Stage10D.Annulus.annularArgument p z - regularisedCauchy p z) := by
  exact @ConstrainedGinibre.Conditional.cauchyDifference_entire Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval p

end ConstrainedGinibre
end
