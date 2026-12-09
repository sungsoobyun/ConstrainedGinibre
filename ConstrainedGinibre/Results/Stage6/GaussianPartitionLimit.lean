module

public import ConstrainedGinibre.Stage6.Frozen.GaussianPartitionLimit
public import ConstrainedGinibre.ProofInputs.Stage10E.Provider

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem gaussianPartition_limit  :
    Tendsto (fun N => scaledLog N (ginibrePartition N univ)) atTop (𝓝 (-(3/4 : ℝ))) := by
  exact @ConstrainedGinibre.Conditional.gaussianPartition_limit Stage10E.ginibreLaw

end ConstrainedGinibre
end
