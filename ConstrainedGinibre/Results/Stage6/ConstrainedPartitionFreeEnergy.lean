module

public import ConstrainedGinibre.Stage6.Frozen.ConstrainedPartitionFreeEnergy
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.NewtonC
public import ConstrainedGinibre.ProofInputs.Providers
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.Stage10F.Provider
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem constrained_partition_freeEnergy
     (q : QParam) :
    Tendsto (fun N => scaledLog N (ginibrePartition N (hardHalfPlane (qWall q))))
      atTop (𝓝 (-(3 / 4 + mixedRate q))) := by
  exact @ConstrainedGinibre.Conditional.constrained_partition_freeEnergy Stage10F.gaussianWZ Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity Stage10B.frostman Stage10B.gaussianUnique q

end ConstrainedGinibre
end
