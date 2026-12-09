module

public import ConstrainedGinibre.Stage9.Frozen.FullRateHasDerivAt
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem fullRate_hasDerivAt
      (a : ℝ) :
    HasDerivAt fullRate (2*fullFirstMoment a) a := by
  exact @ConstrainedGinibre.Conditional.fullRate_hasDerivAt Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval a

end ConstrainedGinibre
end
