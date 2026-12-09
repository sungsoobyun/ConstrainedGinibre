module

public import ConstrainedGinibre.Stage4.Frozen.SliceLimitMass
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem sliceLimit_mass
      (q : QParam) :
    IsProbabilityMeasure (sliceLimit q) := by
  exact @ConstrainedGinibre.Conditional.sliceLimit_mass Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval q

end ConstrainedGinibre
end
