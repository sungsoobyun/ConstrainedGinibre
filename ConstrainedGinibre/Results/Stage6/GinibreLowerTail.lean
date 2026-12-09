module

public import ConstrainedGinibre.Stage6.Frozen.GinibreLowerTail
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.NewtonC
public import ConstrainedGinibre.ProofInputs.Providers
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.Stage10E.Provider
public import ConstrainedGinibre.ProofInputs.Stage10F.Provider
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem ginibre_lowerTail
    (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2)) :
    ∃ q : QParam, qWall q = a ∧
      Tendsto (fun N => scaledLog N (ginibreEigenvalueLaw N (allIn N (hardHalfPlane a))))
        atTop (𝓝 (-mixedRate q)) ∧
      Tendsto (fun N => scaledLog N (ginibreMatrixLaw N (matrixHalfPlane N a)))
        atTop (𝓝 (-mixedRate q)) := by
  exact @ConstrainedGinibre.Conditional.ginibre_lowerTail Stage10E.ginibreLaw Stage10F.gaussianWZ Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity Stage10B.frostman Stage10B.gaussianUnique a ha

end ConstrainedGinibre
end
