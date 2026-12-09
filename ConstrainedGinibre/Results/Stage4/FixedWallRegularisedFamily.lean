module

public import ConstrainedGinibre.Stage4.Frozen.FixedWallRegularisedFamily
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem fixedWall_regularised_family
      (q : QParam) :
    ∃ m : Ici (0 : ℝ) → ProbabilityMeasure ℂ, TracksRegularised (qWall q) m := by
  exact @ConstrainedGinibre.Conditional.fixedWall_regularised_family Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval q

end ConstrainedGinibre
end
