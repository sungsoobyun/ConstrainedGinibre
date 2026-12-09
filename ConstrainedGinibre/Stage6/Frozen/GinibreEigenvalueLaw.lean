module

public import ConstrainedGinibre.Stage5
public import ConstrainedGinibre.Stage6.Frozen.ConfigArea
public import ConstrainedGinibre.Stage6.Frozen.GinibreWeight
public import ConstrainedGinibre.Stage6.Frozen.GinibrePartition

/-! Stage 6 v2. ginibreEigenvalueLaw. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def ginibreEigenvalueLaw (N : ℕ) : Measure (Fin N → ℂ) :=
  (ginibrePartition N univ)⁻¹ • (configArea N).withDensity (fun z => ENNReal.ofReal (ginibreWeight N z))

end ConstrainedGinibre
end
