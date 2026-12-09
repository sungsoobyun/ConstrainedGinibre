module

public import ConstrainedGinibre.Stage3.Frozen.RegularisedMeasureMass
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem regularisedMeasure_mass
      (p : MixedWall) :
    regularisedMeasure p univ = 1 := by
  exact @ConstrainedGinibre.Conditional.regularisedMeasure_mass Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval p

end ConstrainedGinibre
end
