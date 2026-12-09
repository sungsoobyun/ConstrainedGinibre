module

public import ConstrainedGinibre.Stage6.Frozen.GaussianPartitionExact
public import ConstrainedGinibre.ProofInputs.Stage10E.Provider

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem gaussianPartition_exact  (N : ℕ) (hN : 0 < N) :
    (ginibrePartition N univ).toReal =
      (N.factorial : ℝ) * (∏ j ∈ Finset.range N, (j.factorial : ℝ)) / (N : ℝ) ^ (N * (N+1) / 2) := by
  exact @ConstrainedGinibre.Conditional.gaussianPartition_exact Stage10E.ginibreLaw N hN

end ConstrainedGinibre
end
