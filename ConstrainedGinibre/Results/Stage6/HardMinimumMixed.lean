module

public import ConstrainedGinibre.Stage6.Frozen.HardMinimumMixed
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

theorem hardMinimum_mixed
      (q : QParam) :
    quadraticWeightedEnergy 0 (explicitHardMeasure q) = gaussianMinimum (hardHalfPlane (qWall q)) ∧
    (gaussianMinimum (hardHalfPlane (qWall q)) : EReal) = (((3/4 : ℝ) + mixedRate q : ℝ) : EReal) := by
  exact @ConstrainedGinibre.Conditional.hardMinimum_mixed Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity Stage10B.frostman Stage10B.gaussianUnique q

end ConstrainedGinibre
end
