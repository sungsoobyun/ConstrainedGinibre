module

public import ConstrainedGinibre.Stage4.Frozen.SliceLimitMinimises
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

theorem sliceLimit_minimises
    (q : QParam) :
    IsHardWallEquilibrium (qWall q) (sliceLimit q) ∧
    ∀ ν : ProbabilityMeasure ℂ, hardWallEnergy (qWall q) (sliceLimit q) ≤
      hardWallEnergy (qWall q) (ν : Measure ℂ) := by
  exact @ConstrainedGinibre.Conditional.sliceLimit_minimises Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity Stage10B.frostman q

end ConstrainedGinibre
end
