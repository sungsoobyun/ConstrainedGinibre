module

public import ConstrainedGinibre.Stage6.Frozen.MatrixHalfPlaneLaw
public import ConstrainedGinibre.ProofInputs.Stage10E.Provider

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem matrixHalfPlane_law  (N : ℕ) (hN : 0 < N) (a : ℝ) :
    MeasurableSet (matrixHalfPlane N a) ∧
    ginibreMatrixLaw N (matrixHalfPlane N a) = ginibreEigenvalueLaw N (allIn N (hardHalfPlane a)) := by
  exact @ConstrainedGinibre.Conditional.matrixHalfPlane_law Stage10E.ginibreLaw N hN a

end ConstrainedGinibre
end
